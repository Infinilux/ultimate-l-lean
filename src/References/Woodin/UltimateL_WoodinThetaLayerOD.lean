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

noncomputable def thetaLayerFormula : Formula 1 3 :=
  .existsE (.conj (v_sigma_m (.bound 3) .newest)
    (.existsE (.conj (.mem .newest (.bound 1))
      (.conj (lr_rel_m thetaSeed (.bound 1) layerArgs)
        (Relative.ja_value_m .newest (.bound 4) (.bound 2))))))

theorem thetaLayer_closed : thetaLayerFormula.FreeClosed :=
  ⟨v_sigma_m_freeClosed _ _ rfl rfl, ⟨rfl, rfl⟩,
    lr_rel_closed_l _ thetaSeed_closed _ _ rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))),
    Relative.ja_value_m_freeClosed _ _ _ rfl rfl rfl⟩

noncomputable def thetaLayerSchema : UnarySchema 2 :=
  ⟨closedₛ[thetaLayer_closed] thetaLayerFormula⟩

variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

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
  have oθ : M.IsOrdinal θ.val :=
    (KP.kp_ord_image_l (ZF.modelsKP k) (ZF.modelsKP Z)
      Subtype.val (fun _ _ h => Subtype.ext h) (rank_inclusion tr d.ne)).mp ord
  let ρ : Env M 2 := ⟨fun i => [θ.val,d.α].get i, fun _ => θ.val⟩
  refine od_of_unique_l Z thetaLayerSchema ρ
    (Fin.cases oθ (Fin.cases level.1 (fun i => i.elim0))) ?_
  intro y
  have read (t : K.Domain) :
      Formula.satisfies (((ρ.push y).push d.X).push t.val)
        (lr_rel_m thetaSeed (.bound 1) layerArgs) ↔
      ∃ b, K.mem b g ∧ ∃ u : Seed (M := K) b r t, ThetaAt k u θ := by
    let η : Env K 2 := ⟨fun i => [t,θ].get i, fun _ => θ⟩
    exact (sc_relative_sat_l tr d.ne thetaSeed thetaSeed_closed η
      (((ρ.push y).push d.X).push t.val) (.bound 1) layerArgs rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).trans
      (thetaSeed_iff k real good η ord)
  simp only [schema_read, thetaLayerSchema, thetaLayerFormula, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    v_sigma_sat_l (ZF.modelsKP Z), Relative.ja_value_sat_l]
  constructor
  · rintro ⟨V, hv, T, ht, test, hy⟩
    obtain rfl := ZF.v_unique_l I Z hv d.rank
    let t : K.Domain := ⟨T, ht⟩
    obtain ⟨b, hb, u, th'⟩ := (read t).mp test
    exact (ja_at_cut_eq_iff Z d k (s := t) (Y := y) ⟨level.1, hy⟩ level).mpr
      (sep hb ha u seed th' th)
  · rintro rfl
    exact ⟨d.X, d.rank, s.val, s.property, (read s).mpr ⟨a, ha, seed, th⟩, level.2⟩

theorem od_ja_at_cut {w r g f a s : K.Domain} {Y : M.Domain}
    (real : Baire_d J w r) (good : TopGamma (M := K) w r g)
    (finite : Fseq_space_d J w w f) (alts : Wadge.Alternatives (M := K) r g f)
    (ha : K.mem a g) (seed : Seed (M := K) a r s)
    (level : Ja_d (M := M) s.val d.α Y) : Od_d (M := M) Y := by
  obtain ⟨θ, th⟩ := theta_exists (la_model_zf_l s k seed.transitive) (seed.real k)
  exact od_ja_at_cut_of_theta Z d k real good (Wadge.theta_separates k real good finite alts)
    ha seed (θ := θ.val) ⟨θ, rfl, th⟩ level

#print axioms od_ja_at_cut_of_theta
#print axioms od_ja_at_cut
end UltimateL.Intro.RankMarker
