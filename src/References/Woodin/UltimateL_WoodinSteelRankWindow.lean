import UltimateL_WoodinSteelAccessibleRankCopy
import UltimateL_WoodinSteelWindowCanonicalIndex
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # Construct the HC window inside an actual accessible rank

No HC window, set of reals, hereditary budget or index graph is input.
The bounded rank need not satisfy KP. If its height is in addition
inaccessible, its entire native ZFC theory provides each Jensen-stage
certificate inside the same cut. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing
universe u
variable {M : Structure.{u}}

/-- The inclusion and the canonical collapse of a genuinely bounded
rank are the two legs. For the hereditary budget we need only a limit
cardinal χ strictly between ω and the height, and native DC. -/
theorem steel_rank_hc_window (Z : M.Models ZF) {w χ θ D : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) χ)
    (lim : M.IsLimitOrdinal χ) (below : M.mem w χ) (room : M.mem χ θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ D) (acc : Acc M.mem θ) :
    ∃ (ne : ∃ x, M.mem x D) (a : SteelHCWindow (steelSetCut D ne) M sg_structure.{u}),
      a.inside = steelCutInclusion (v_transitive_l _ rank) ne ∧
      a.out = steelRankCopy Z rank acc ne ∧ a.w.val = w ∧ a.χ = χ := by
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
  let ne : ∃ x, M.mem x D := ⟨w,wD⟩
  let a : SteelHCWindow (steelSetCut D ne) M sg_structure.{u} :=
    { inside := steelCutInclusion tr ne, out := steelRankCopy Z rank acc ne, model := Z,
      w := ⟨w,wD⟩, zero := ⟨zero,tr w wD zero zw⟩, f := ⟨f,fD⟩, g := ⟨g,gD⟩,
      R := ⟨R,rD⟩, budget := ⟨H,inH⟩, χ := χ, numbers := hw, empty := empty,
      zw := zw, index := idx, baire := real, dc := dc, lim := lim, above := below, hereditary := hH }
  exact ⟨ne,a,rfl,rfl,rfl,rfl⟩

/-- If the chosen accessible height is inaccessible internally then the
native recursion starts inside the literal cut, for *each* seed and
index it contains. No stage certificates are premises. -/
theorem steel_inaccessible_cut_levels (C : M.Models ZFC) {w θ D : M.Domain}
    (hw : M.IsOmega w) (above : M.mem w θ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ D)
    (ne : ∃ x, M.mem x D) :
    ∀ S α : (steelSetCut D ne).Domain, ∃ Y : (steelSetCut D ne).Domain, Relative.Ja_value_d S α Y := by
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨_,_,mem,theory⟩ := zc_inaccessible_l C hw above reg strong rank
  let nb : Nonempty {x // M.mem x D} := ne.elim (fun a h => ⟨⟨a,h⟩⟩)
  have native : (steelSetCut D ne).Models ZFC := theory.membership_l I Z hw mem nb
  exact fun S α => Relative.ja_value_exists_l S (ZF.models_kpi_l (ZFC.models_zf_l native)) α

#print axioms steel_rank_hc_window
#print axioms steel_inaccessible_cut_levels
end UltimateL.Intro.WeakCollapse
