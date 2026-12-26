import UBStrongCodeAtomRows
import ColumnVpGameInterface
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- Exact transfer of the weak game output through a full local code
isomorphism. The range may contain dummy labels, which are ignored by
the actual condition/dense predicates. -/
theorem vp_induced_output_pullback {a b l z E T c B L z' E' T' cut Q P v y : M.Domain}
    (inj : M.IsSetInjectionFromTo J v cut Q)
    (sa : M.MemberSubset a cut) (sb : M.MemberSubset b cut) (zc : M.mem z cut)
    (range : ∀ q,M.mem q P ↔ VpRange v q)
    (cond : ∀ i q,Rd_entry_d i q v → (M.mem i a ↔ M.mem q c))
    (dense : ∀ i q,Rd_entry_d i q v → (M.mem i b ↔ M.mem q B))
    (zero : Rd_entry_d z z' v)
    (order : ∀ i j q r,Rd_entry_d i q v → Rd_entry_d j r v → M.mem i a → M.mem j a →
      (Rd_entry_d i j l ↔ Rd_entry_d q r L))
    (inc : ∀ i j q r,Rd_entry_d i q v → Rd_entry_d j r v → M.mem i b → M.mem j a →
      (Rd_entry_d i j E ↔ Rd_entry_d q r E'))
    (digit : ∀ i q k,Rd_entry_d i q v → M.mem i a → (Rd_entry_d i k T ↔ Rd_entry_d q k T'))
    (bottom : ∀ i,M.mem i a → Rd_entry_d i z l → i=z)
    (out : VpGameOutput c B L z' E' T' P y) :
    VpIndexOutput a b l z E T y := by
  -- Keep the existing public parameter for compatibility.
  have _ := zc
  obtain ⟨H,filter,hits,output⟩ := out
  obtainₛ F,fl := ⟪i ∈ a | ∃ q ∈ H,rd_entry0_sat_l(i,q,v)⟫
  have fs : M.MemberSubset F a := fun i fi=>((fl i).mp fi).1
  have read i q (iq : Rd_entry_d i q v) (ia : M.mem i a) : M.mem i F ↔ M.mem q H := by
    constructor
    · rintro if'
      obtain ⟨_,r,rH,ir⟩ := (fl i).mp if'
      exact inj.1.1.2 i r q ir iq ▸ rH
    · intro qH
      exact (fl i).mpr ⟨ia,q,qH,iq⟩
  have ontoH q (qH : M.mem q H) : ∃ i,M.mem i F ∧ Rd_entry_d i q v := by
    have hc := filter.2.1 q qH
    obtain ⟨i,iq⟩ := (range q).mp hc.2.1
    have ia := (cond i q iq).mpr hc.1
    exact ⟨i,(read i q iq ia).mpr qH,iq⟩
  have nz : ¬ M.mem z F := fun zf=>
    (filter.2.1 z' ((read z z' zero (fs z zf)).mp zf)).2.2 (fun _=>Iff.rfl)
  have non : ∃ i,M.mem i F := by
    obtain ⟨q,qH,qc⟩ := filter.1
    obtain ⟨i,if',iq⟩ := ontoH q qH
    exact ⟨i,if'⟩
  refine ⟨F,⟨fs,nz,non,?_,?_⟩,?_,?_⟩
  · intro i if' j ja ij
    have ia := fs i if'
    obtain ⟨q,_,iq⟩ := inj.1.2.2 i (sa i ia)
    obtain ⟨r,_,jr⟩ := inj.1.2.2 j (sa j ja)
    have qH := (read i q iq ia).mp if'
    have rn : ¬ M.SameMembers r z' := by
      intro eq
      have eq' := Z.1.eq_of_same_members r z' eq
      have jz := inj.2 j z z' (eq' ▸ jr) zero
      subst j
      exact nz (bottom i ia ij ▸ if')
    have rp := (range r).mpr ⟨j,jr⟩
    have rH := filter.2.2.1 q qH r rp ⟨(cond j r jr).mp ja,rn,(order i j q r iq jr ia ja).mp ij⟩
    exact (read j r jr ja).mpr rH
  · intro i if' j jf'
    have ia := fs i if'
    have ja := fs j jf'
    obtain ⟨q,_,iq⟩ := inj.1.2.2 i (sa i ia)
    obtain ⟨r,_,jr⟩ := inj.1.2.2 j (sa j ja)
    obtain ⟨s,sH,sq,sr⟩ := filter.2.2.2 q ((read i q iq ia).mp if') r ((read j r jr ja).mp jf')
    obtain ⟨k,kF,ks⟩ := ontoH s sH
    have ka := fs k kF
    exact ⟨k,kF,(order k i s q ks iq ka ia).mpr sq,(order k j s r ks jr ka ja).mpr sr⟩
  · intro i ib
    obtain ⟨q,_,iq⟩ := inj.1.2.2 i (sb i ib)
    obtain ⟨r,rH,qr⟩ := hits q ((dense i q iq).mp ib) ((range q).mpr ⟨i,iq⟩)
    obtain ⟨j,jF,jr⟩ := ontoH r rH
    exact ⟨j,jF,(inc i j q r iq jr ib (fs j jF)).mpr qr⟩
  · intro k
    refine (output k).trans ⟨?_,?_⟩
    · rintro ⟨q,qH,qk⟩
      obtain ⟨i,if',iq⟩ := ontoH q qH
      exact ⟨i,if',(digit i q k iq (fs i if')).mpr qk⟩
    · rintro ⟨i,if',ik⟩
      have ia := fs i if'
      obtain ⟨q,_,iq⟩ := inj.1.2.2 i (sa i ia)
      exact ⟨q,(read i q iq ia).mp if',(digit i q k iq ia).mp ik⟩

#print axioms vp_induced_output_pullback
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
