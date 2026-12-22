import UltimateL_CaptureHull

/-!
# Poveda 2.8: the local-to-global step and the cutoff issue

`Good` uses the *old* cutoff on both sides, as in Definition 2.4 and the
last paragraph of p. 6, and keeps the local witness in the appropriate
size class. `capture_lift` is the actual large-hull construction. This
file does not assume or assert the full stated club argument.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim
open UltimateL.Capture

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
    {k : Kind} {ω δ A B X Y J D T G R S N b E : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}

/-- Conversion to the actual upstream capture predicate. -/
theorem capture_iff_meets :
    Ch_capture_d (M := M) E X ↔
      meets (towerSupport M) (towerMember M) (members M X) (members M E) := by
  constructor
  · rintro ⟨p, pe, px, t, tp, tx, ts, all⟩
    refine ⟨p, pe, px, t, tp, ?_⟩
    intro x
    exact ⟨fun hx => ⟨tx x hx, ts x hx⟩,
      fun ⟨hx, z, zp, xz⟩ => all z zp x xz hx⟩
  · rintro ⟨p, pe, px, t, tp, spec⟩
    exact ⟨p, pe, px, t, tp, fun x h => ((spec x).mp h).1,
      fun x h => ((spec x).mp h).2, fun z zp x xz hx =>
        (spec x).mpr ⟨hx, z, zp, xz⟩⟩

/-- No preservation of capture is postulated: it follows from the exact
trace below the rank containing the entire antichain. -/
theorem capture_transfer (trans : M.TransitiveSet R) (below : Sub M E R)
    (hn : Trace M N R S) (hy : Trace M Y R S)
    (cap : Ch_capture_d E N) : Ch_capture_d E Y := by
  obtain ⟨p, pe, hp⟩ := capture_iff_meets.mp cap
  have pr := below p pe
  have sr : sub (towerSupport M p) (members M R) := by
    rintro x ⟨z, zp, xz⟩
    exact trans z (trans p pr z zp) x xz
  exact capture_iff_meets.mpr ⟨p, pe, hp.of_trace pr sr
    ((members_trace hy).symm.trans (members_trace hn))⟩

/-- The small, old-cutoff version used by the hull argument. -/
def Good (I : 𝒞.Interpretation M) (k : Kind) (ω δ : M.Domain)
    (r : M.Domain → M.Domain → Prop) (B E J : M.Domain) : Prop :=
  ∃ N, Elem M r B N ∧ Small I k ω δ N ∧ EndExt M δ (V_d I) N J ∧ Ch_capture_d E N

section Kuratowski
variable (C : M.Models ZFC)
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- Claim 2.8.2 and the last line of Lemma 2.8. Here R is Vδ, B is
V(δ+1) or a larger rank, E is a family of tower conditions in Vδ.
The elementary local extension is the input of this lifting theorem;
its existence is the separate reflection problem. -/
theorem capture_lift {r' : M.Domain → M.Domain → Prop} (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ b B) (vr : V_d I₀ δ R) (db : M.mem δ b)
    (ba : Sub M B A) (below : Sub M E R)
    (sk : SkolemGraph I₀ ω A D T G r) (hx : XCond I₀ k ω δ r A names X)
    (tr : Trace M X B J) (good : Good I₀ k ω δ r' B E J)
    (code : BoundedGraphs I₀ ω A X R B T G r) :
    ∃ Y, XCond I₀ k ω δ r A names Y ∧ EndExt M δ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨N, en, sn, ext, cap⟩ := good
  obtain ⟨U, tu⟩ := KP.intersection_exists_d (ZF.modelsKP Z) N R
  have seed : Trace M N R U := tu
  obtain ⟨Y, hull, hy⟩ := sk.seed C hw above card hx (sn.mono Z seed.left)
    (seed.left.trans (en.1.trans ba))
  have eq := seed_exact C hw std rank sk hx.1 en
    (fun v xv vb => ext.1 _ ((tr v).mpr ⟨xv, vb⟩)) seed hull code
  have db' : Sub M δ B := fun x dx =>
    ZF.v_ordinal_mem_l I₀ Z rank ((v_ordinal_l I₀ rank).transitive δ db x dx)
  refine ⟨Y, hy, ⟨hull.1, ?_⟩, capture_transfer (v_transitive_l I₀ vr) below seed eq cap⟩
  intro x lowx xy
  have xr : M.mem x R := by
    obtain ⟨β, _, hd, W, vw, xw⟩ := lowx
    exact v_transitive_l I₀ vr W (ZF.v_mem_l I₀ Z vw vr hd) x xw
  have xn := seed.left x ((eq x).mpr ⟨xy, xr⟩)
  exact tr.left x (ext.2 x (lowx.trace tr db') xn)

end Kuratowski

/-! ## Why the smallness restriction matters

Under the upstream convention for stationarity on the whole powerset
the singleton consisting of the entire carrier B is stationary. The model
B is elementary in itself, but sup(B ∩ δ) = δ, not an ordinal below δ.
Thus the bound used on p. 6 cannot follow from elementarity and *full*
stationarity alone. This does not refute the small-model version.
-/

theorem whole_singleton_stationary (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    (hw : M.IsOmega ω) (B : M.Domain) :
    ∃ S L, M.IsSingletonOf L B ∧ Fs_stationary_d I ω B S L := by
  obtain ⟨L, hL⟩ := KP.exists_singleton (ZF.modelsKP Z) B
  obtain ⟨S, hS⟩ := ZF.fseq_space_exists_l I Z hw B
  refine ⟨S, L, hL, hS, ?_, ⟨B, (hL B).mpr rfl⟩, ?_⟩
  · intro a ha
    obtain rfl := (hL a).mp ha
    exact fun _ h => h
  · intro F hf
    exact ⟨B, (hL B).mpr rfl, fun _ _ _ _ _ h => hf.output_mem_of_pairMember h⟩

theorem whole_cut (cofinal : ∀ α, M.mem α δ → ∃ β, M.mem β δ ∧ M.mem α β)
    (ord : M.IsOrdinal δ) (inside : Sub M δ B) : IsCut M δ B δ := by
  intro α
  constructor
  · intro ha
    obtain ⟨β, hb, h⟩ := cofinal α ha
    exact ⟨β, inside β hb, hb, h⟩
  · rintro ⟨β, _, hb, h⟩
    exact ord.transitive β hb α h

theorem whole_not_small (Z : M.Models ZF)
    (cofinal : ∀ α, M.mem α δ → ∃ β, M.mem β δ ∧ M.mem α β)
    (reg : M.IsRegularCardinal I δ) (above : M.mem ω δ)
    (inside : Sub M δ B) (k : Kind) : ¬ Small I k ω δ B := by
  intro h
  exact KP.mem_irrefl_d (ZF.modelsKP Z) δ
    (h.cut_mem Z reg above (whole_cut cofinal reg.isCardinal.1 inside))

/-- A concrete obstruction to dropping the size qualification from
δ(M)<δ in the full-powerset stationary argument. -/
theorem stationary_without_small_cut (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal δ)
    (cofinal : ∀ α, M.mem α δ → ∃ β, M.mem β δ ∧ M.mem α β)
    (inside : Sub M δ B) (r : M.Domain → M.Domain → Prop) :
    ∃ S L, Fs_stationary_d I ω B S L ∧
      ∀ X, M.mem X L → Elem M r B X ∧ ∀ d, IsCut M δ X d → ¬ M.mem d δ := by
  obtain ⟨S, L, hL, stat⟩ := whole_singleton_stationary I Z hw B
  refine ⟨S, L, stat, ?_⟩
  intro X hx
  obtain rfl := (hL X).mp hx
  refine ⟨⟨Sub.refl _ _, fun _ _ _ => Iff.rfl⟩, ?_⟩
  intro d hd h
  obtain rfl := hd.unique (whole_cut cofinal ord inside) Z.1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ h

end UltimateL.CaptureModel
