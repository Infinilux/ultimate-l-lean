import ColumnLCFDUpperRank
import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

/-- If the two alphabets and each of their letters are fixed, the whole
actual Cartesian product and all its pairs are fixed. -/
theorem lcfd_fixed_product {w X R Y S b d j A B P : M.Domain}
    (hw:M.IsOmega w) (xt:M.TransitiveSet X) (yt:M.TransitiveSet Y)
    (mx:Smem_d I b X R) (my:Smem_d I d Y S) (hj:Smap_d I w b d X Y j)
    (a:Rd_entry_d A A j) (b':Rd_entry_d B B j) (pa:∀x,M.mem x A→Rd_entry_d x x j)
    (pb:∀x,M.mem x B→Rd_entry_d x x j)
    (hP:M.mem P X) (prod:M.IsCartesianProduct I P A B) :
    Rd_entry_d P P j ∧ ∀p,M.mem p P→Rd_entry_d p p j := by
  have each p (hp : M.mem p P) : Rd_entry_d p p j := by
    obtain ⟨x,hx,y,hy,pair⟩:=(prod p).mp hp
    exact hj.fixed_pair_l Z hw xt yt mx my (xt P hP p hp) pair (pa x hx) (pb y hy)
  obtain ⟨Q,_,pq⟩:=hj.1.1.2.2 P hP
  have tr := smap_delta_l I Z hw xt yt mx my hj (n:=3)
    (sh_product_m (.bound 0) (.bound 1) (.bound 2))
    (by simp -implicitDefEqProofs) (sh_product_delta_l ..)
    ⟨Fin.cases P (Fin.cases A (fun _=>B)),fun _=>P⟩
    ⟨Fin.cases Q (Fin.cases A (fun _=>B)),fun _=>Q⟩ (Fin.cases pq (Fin.cases a (fun _=>b')))
  have prod' := (sh_product_sat_l K ..).mp (tr.mp ((sh_product_sat_l K ..).mpr prod))
  have eq := Z.1.eq_of_same_members Q P (fun p => (prod' p).trans (prod p).symm)
  exact ⟨eq ▸ pq,each⟩

/-- The syntax pool for arbitrary native finite formulas is literally
fixed, including every nonstandard internal program, under the upper
ultrapower. This uses only finite-sequence and pair formation. -/
theorem lcfd_fixed_syntax {w η X R Y S b d j P O J C : M.Domain}
    (hw:M.IsOmega w) (rx:V_d I η X) (lim:M.IsLimitOrdinal η) (wX:M.mem w X)
    (yt:M.TransitiveSet Y) (mx:Smem_d I b X R) (my:Smem_d I d Y S) (hj:Smap_d I w b d X Y j)
    (prod:M.IsCartesianProduct I P w w) (ops:M.IsCartesianProduct I O w P)
    (js:Fseq_space_d I w O J) (codes:Scode_d I w C) :
    Rd_entry_d w w j ∧ Rd_entry_d O O j ∧ Rd_entry_d C C j ∧
    (∀ f,M.mem f J→Rd_entry_d f f j) ∧ (∀ a,M.mem a C→Rd_entry_d a a j) := by
  have xt:=v_transitive_l I rx
  have wfix:=hj.omega_l I Z hw xt yt mx my wX
  have nf:=hj.natural_l Z hw xt yt mx my wX
  have pX:=ZF.v_product_mem_l I Z rx lim wX wX prod
  have oX:=ZF.v_product_mem_l I Z rx lim wX pX ops
  have jX:=ZF.v_fseq_mem_l I Z rx lim hw wX oX js
  have cp:=lcfd_fixed_product Z hw xt yt mx my hj wfix wfix nf nf pX prod
  have co:=lcfd_fixed_product Z hw xt yt mx my hj wfix cp.1 nf cp.2 oX ops
  have cj:=hj.fixed_fseq_l Z hw xt yt mx my wX co.1 co.2 jX js
  have cX:=scode_rank_mem_l Z hw lim rx wX codes
  obtain ⟨U,up⟩:=ZF.exists_cartesianProduct Z I J w
  have uX:=ZF.v_product_mem_l I Z rx lim jX wX up
  have cu:=lcfd_fixed_product Z hw xt yt mx my hj cj.1 wfix cj.2 nf uX up
  have sub : M.MemberSubset C U := by
    intro a ha
    obtain ⟨n,F,r,pair,prog,hr⟩:=(codes a).mp ha
    have fF : M.IsSetFunctionFromTo I F n O := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi=>by
      obtain ⟨x,hix⟩:=(prog.2.1.2.2 i).mp hi
      exact ⟨x,sfm_node_mem_l I Z hw prod ops (hw.transitive K n prog.1 i hi) (prog.2.2 i x hix),hix⟩⟩
    exact (up a).mpr ⟨F,(js F).mpr ⟨n,prog.1,fF⟩,r,hw.transitive K n prog.1 r hr,pair⟩
  exact ⟨wfix,co.1,hj.fixed_subset_l Z hw xt yt mx my cu.1 cu.2 cX sub,cj.2,fun a ha=>cu.2 a (sub a ha)⟩

#print axioms lcfd_fixed_product
#print axioms lcfd_fixed_syntax
end UltimateL.RouteLCFD
