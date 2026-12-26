import UltimateL_WoodinSteelRankWindow

/-! # Two internally presented charts suffice for the actual set witness

In each model its rank and its set-valued Jensen recursion are native.
The common comparison can itself be ill-founded and have nonstandard
natural numbers. No code in an externally wellfounded universe, no
external rank accessibility and no previously matched set witness occur. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v z u' v'
variable {M : Structure.{u}} {V : Structure.{v}}

/-- Build an actual HC chart for a native rank with its given comparison
map. No wellfoundedness of the rank or the ambient is required. -/
theorem steel_native_rank_window (Z : M.Models ZF) {w RB χ θ D : M.Domain}
    (hw : M.IsOmega w) (Ba : Baire_d (kp_pair_l (ZF.modelsKP Z)) w RB)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) χ)
    (lim : M.IsLimitOrdinal χ) (below : M.mem w χ) (room : M.mem χ θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ D) (ne : ∃ x, M.mem x D)
    (out : FullMap (steelSetCut D ne) V) :
    ∃ a : SteelHCWindow (steelSetCut D ne) M V,
      a.inside = steelCutInclusion (v_transitive_l _ rank) ne ∧ a.out = out ∧
      a.w.val = w ∧ a.χ = χ ∧ a.R.val = RB := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨U,ru⟩ := ZF.v_exists_l I Z card.1
  obtain ⟨H,hH⟩ := ZF.h_exists_l I Z card
  have hU : M.MemberSubset H U := by
    intro x xH
    obtain ⟨T,μ,tc,hμ,size⟩ := (hH x).mp xH
    exact ZF.rk_transitive_bound_l I Z tc.1 card hμ size ru x tc.2.1
  have inH := (ZF.v_unfold_l I Z rank H).mpr ⟨χ,U,room,ru,hU⟩
  have wH := ZF.h_ordinal_l I Z lim hH below
  have tr := v_transitive_l I rank
  have wD := tr H inH w wH
  obtain ⟨R,real⟩ := baire_exists_l I Z hw
  have rs : M.MemberSubset R H := fun r hr =>
    kq_function_hmem_l Z hw lim below hH wH wH ((real.2 r).mp hr)
  have rD := (ZF.v_unfold_l I Z rank R).mpr ⟨χ,U,room,ru,fun x h => hU _ (rs x h)⟩
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z hw
  have fD := tr R rD f ((real.2 f).mpr (fn0_function_l k idx.fst))
  have gD := tr R rD g ((real.2 g).mpr (fn0_function_l k idx.snd))
  obtain ⟨zero,empty,zw⟩ := hw.1.1
  let a : SteelHCWindow (steelSetCut D ne) M V :=
    { inside := steelCutInclusion tr ne, out := out, model := Z,
      w := ⟨w,wD⟩, zero := ⟨zero,tr w wD zero zw⟩, f := ⟨f,fD⟩, g := ⟨g,gD⟩,
      R := ⟨R,rD⟩, budget := ⟨H,inH⟩, χ := χ, numbers := hw, empty := empty,
      zw := zw, index := idx, baire := real, dc := dc, lim := lim, above := below, hereditary := hH }
  exact ⟨a,rfl,rfl,rfl,rfl,baire_unique_l I Z.1 real Ba⟩

variable {K : Structure.{z}} {N : Structure.{u'}} {L : Structure.{v'}}

/-- An upper set witness is located and read on the lower chart.
Both native Jensen runs and all four canonical coding coordinates are
deduced, not taken as matched data. The chart models can in particular
be the internally inaccessible rank models of the raw tower comparison. -/
theorem steel_native_chart_reads_witness (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (Z : V.Models ZF) (k : K.Models KPi) (l : L.Models KPi)
    (rs : a.out.map a.R = b.out.map b.R)
    {S A α : K.Domain} {S' A' β : L.Domain}
    (s : a.out.map S = b.out.map S') (p : a.out.map A = b.out.map A') (o : a.out.map α = b.out.map β)
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → L.Domain)
    (same : ∀ i, a.out.map (xs i) = b.out.map (ys i)) {T : N.Domain}
    (upper : HcWitnessAt (b.inside.map S') (b.inside.map b.w) (b.inside.map b.R) (b.inside.map A')
      (b.inside.map β) T φ (b.inside.map ∘ ys)) :
    ∃ B : K.Domain, ∃ B' : L.Domain, b.inside.map B' = T ∧ a.out.map B = b.out.map B' ∧
      HcWitnessAt (a.inside.map S) (a.inside.map a.w) (a.inside.map a.R) (a.inside.map A)
        (a.inside.map α) (a.inside.map B) φ (a.inside.map ∘ xs) := by
  obtain ⟨w,zero,f,g⟩ := steel_window_coordinates_eq a b Z
  obtain ⟨_,level⟩ := Relative.ja_value_exists_l S k α
  obtain ⟨_,level'⟩ := Relative.ja_value_exists_l S' l β
  exact steel_witness_via_native_windows a b Z w zero f g rs s p o level level' φ xs ys same upper

#print axioms steel_native_rank_window
#print axioms steel_native_chart_reads_witness
end UltimateL.Intro.WeakCollapse
