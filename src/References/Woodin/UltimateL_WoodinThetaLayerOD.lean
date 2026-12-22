import UltimateL_WoodinThetaSeed

/-! The layer at the height of a ZF cut is OD from the height and the
inner Θ, provided Θ separates the UB-generated models in that cut.
In particular the UB parameter and its seed need not themselves be OD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u

/-- At the innermost binder the slots are T, Vα, Y, θ, α. -/
def layerArgs (i : Fin 2) : Term 5 := [.bound 0, .bound 3].get i

noncomputable def thetaLayerFormula (φ : Formula 1 2) : Formula 1 3 :=
  .existsE (.conj (v_sigma_m (.bound 3) .newest)
    (.existsE (.conj (.mem .newest (.bound 1))
      (.conj (lr_rel_m φ (.bound 1) layerArgs)
        (Relative.ja_value_m .newest (.bound 4) (.bound 2))))))

theorem thetaLayer_closed (φ : Formula 1 2) (cl : φ.FreeClosed) : (thetaLayerFormula φ).FreeClosed :=
  ⟨v_sigma_m_freeClosed _ _ rfl rfl, ⟨rfl, rfl⟩,
    lr_rel_closed_l _ cl _ _ rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))),
    Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl⟩

noncomputable def thetaLayerSchema (φ : Formula 1 2) (cl : φ.FreeClosed) : UnarySchema 2 :=
  ⟨closedₛ[thetaLayer_closed φ cl] (thetaLayerFormula φ)⟩

variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

include k in
theorem od_ja_from_seed_test {s θ : K.Domain} {Y : M.Domain}
    (φ : Formula 1 2) (cl : φ.FreeClosed) (ord : K.IsOrdinal θ)
    (hit : Formula.satisfies (⟨fun i => [s,θ].get i, fun _ => θ⟩ : Env K 2) φ)
    (same : ∀ t : K.Domain,
      Formula.satisfies (⟨fun i => [t,θ].get i, fun _ => θ⟩ : Env K 2) φ →
      ∀ x : K.Domain, La_d t x ↔ La_d s x)
    (level : Ja_d (M := M) s.val d.α Y) : Od_d (M := M) Y := by
  have oθ : M.IsOrdinal θ.val :=
    (KP.kp_ord_image_l (ZF.modelsKP k) (ZF.modelsKP Z)
      Subtype.val (fun _ _ h => Subtype.ext h) (rank_inclusion tr d.ne)).mp ord
  let ρ : Env M 2 := ⟨fun i => [θ.val,d.α].get i, fun _ => θ.val⟩
  refine od_of_unique_l Z (thetaLayerSchema φ cl) ρ
    (Fin.cases oθ (Fin.cases level.1 (fun i => i.elim0))) ?_
  intro y
  have read (t : K.Domain) :
      Formula.satisfies (((ρ.push y).push d.X).push t.val)
        (lr_rel_m φ (.bound 1) layerArgs) ↔
      Formula.satisfies (⟨fun i => [t,θ].get i, fun _ => θ⟩ : Env K 2) φ := by
    let η : Env K 2 := ⟨fun i => [t,θ].get i, fun _ => θ⟩
    exact sc_relative_sat_l tr d.ne φ cl η
      (((ρ.push y).push d.X).push t.val) (.bound 1) layerArgs rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  simp only [schema_read, thetaLayerSchema, thetaLayerFormula, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    v_sigma_sat_l (ZF.modelsKP Z), Relative.ja_value_sat_l]
  constructor
  · rintro ⟨V, hv, T, ht, test, hy⟩
    obtain rfl := ZF.v_unique_l I Z hv d.rank
    let t : K.Domain := ⟨T, ht⟩
    exact (ja_at_cut_eq_iff Z d k (s := t) (Y := y) ⟨level.1, hy⟩ level).mpr
      (same t ((read t).mp test))
  · rintro rfl
    exact ⟨d.X, d.rank, s.val, s.property, (read s).mpr hit, level.2⟩

theorem od_ja_at_cut_of_theta {w r g a s θ : K.Domain} {Y : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g)
    (sep : ThetaSeparates k r g) (ha : K.mem a g) (seed : Seed (M := K) a r s)
    (th : ThetaAt k seed θ) (level : Ja_d (M := M) s.val d.α Y) :
    Od_d (M := M) Y := by
  have ord : K.IsOrdinal θ := by
    obtain ⟨b, rfl, hb⟩ := th
    let W := la_model_zf_l s k seed.transitive
    have e := la_inner_l k seed.transitive
    exact (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP k)
      Subtype.val e.inj e.full).mp hb.1
  refine od_ja_from_seed_test Z d k thetaSeed thetaSeed_closed ord ?_ ?_ level
  · exact (thetaSeed_iff k real good _ ord).mpr ⟨a, ha, seed, th⟩
  · intro t test
    obtain ⟨b, hb, u, th'⟩ := (thetaSeed_iff k real good _ ord).mp test
    exact sep hb ha u seed th' th

theorem od_ja_at_cut {w r g f a s : K.Domain} {Y : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g)
    (finite : Fseq_space_d J w w f) (alts : Wadge.Alternatives (M := K) r g f)
    (ha : K.mem a g) (seed : Seed (M := K) a r s)
    (level : Ja_d (M := M) s.val d.α Y) : Od_d (M := M) Y := by
  obtain ⟨θ, th⟩ := theta_exists (la_model_zf_l s k seed.transitive) (seed.real k)
  exact od_ja_at_cut_of_theta Z d k real good (Wadge.theta_separates k real good finite alts)
    ha seed (θ := θ.val) ⟨θ, rfl, th⟩ level

#print axioms od_ja_from_seed_test
#print axioms od_ja_at_cut_of_theta
#print axioms od_ja_at_cut
end UltimateL.Intro.RankMarker
