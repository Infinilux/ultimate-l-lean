import UltimateL_WoodinGHNoRealList
import UltimateL_WoodinGHTailDigits

/-! Probe a continuous response at an input consisting of a natural
number and the response's own code. The answer is a subset of D.
The bit pattern of a real is the graph of its digits. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)

set_predicate GhBit / ghBit_m (w N r k) in M using J :=
  ⟪∃ i ∈ w, ∃ j ∈ w, Np_d(N,i,j,k) ∧ rd_entry0_sat_l(i,j,r)⟫

include real np in
theorem gh_bit_unique (xr : M.mem x R) (yr : M.mem y R)
    (same : ∀ k, M.mem k w → (GhBit Z w N x k ↔ GhBit Z w N y k)) : x = y := by
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  apply xf.ext_l Z.1 yf
  intro i iw
  obtain ⟨j,jw,ij⟩ := xf.2.1 i iw
  obtain ⟨k,kw,h⟩ := np_total_l J np iw jw
  obtain ⟨a,_,b,_,p,t⟩ := (same k kw).mp ⟨i,iw,j,jw,h,ij⟩
  obtain ⟨rfl,rfl⟩ := np_injective_l J np h p
  exact ⟨j,ij,t⟩

set_predicate GhProbeKey / ghProbeKey_m (w c k p) in M :=
  ⟪∀ j b, rd_entry0_sat_l(j,b,p) ↔ j ∈ w ∧ GhConsValue(w,k,c,j,b)⟫

include real in
theorem gh_probe_key (cr : M.mem c R) (kw : M.mem n w) :
    ∃ p, M.mem p R ∧ GhProbeKey (M := M) w c n p := by
  have cf := (real.2 c).mp cr
  obtainₛ (point) p,pf,read := ⟪j ∈ w ↦ b ∈ w | GhConsValue(w,n,c,j,b)⟫ using J
  case value =>
    intro j _
    by_cases pred : ∃ i, M.mem i w ∧ M.SuccessorOf j i
    · obtain ⟨i,iw,suc⟩ := pred
      obtain ⟨b,bw,ib⟩ := cf.2.2 i iw
      refine ⟨b,bw,⟨?_,fun no => (no i iw suc).elim⟩,?_⟩
      · intro k _ s
        obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 ((real.1.isOrdinal K).mem iw) suc s
        exact ib
      · intro d m
        exact cf.1.2 i b d ib (m.1 i iw suc)
    · have no i iw s := pred ⟨i,iw,s⟩
      exact ⟨n,kw,⟨fun i iw s => (no i iw s).elim,fun _ => rfl⟩,fun _ k => Eq.symm (k.2 no)⟩
  exact ⟨p,(real.2 p).mpr pf,read⟩

include real in
theorem gh_probe_key_unique (xr : M.mem x R) (yr : M.mem y R)
    (a : GhProbeKey (M := M) w c n x) (b : GhProbeKey (M := M) w c n y) : x = y :=
  ((real.2 x).mp xr).1.1.eq_of_pairMember_iff Z.1 ((real.2 y).mp yr).1.1
    fun i j => (a i j).trans (b i j).symm

include real in
theorem gh_probe_key_decode (xr : M.mem x R) (yr : M.mem y R) (cr : M.mem c R)
    (a : GhProbeKey (M := M) w x i c) (b : GhProbeKey (M := M) w y j c) : x = y ∧ i = j := by
  have cf := (real.2 c).mp cr
  constructor
  · apply (fn0_of_function_l K ((real.2 x).mp xr)).ext_l Z.1 (fn0_of_function_l K ((real.2 y).mp yr))
    intro k kw
    obtain ⟨l,suc,lw⟩ := real.1.1.2 k kw
    obtain ⟨u,_,lu⟩ := cf.2.2 l lw
    exact ⟨u,((a l u).mp lu).2.1 k kw suc,((b l u).mp lu).2.1 k kw suc⟩
  · obtain ⟨d,empty,dw⟩ := real.1.1.1
    obtain ⟨u,_,du⟩ := cf.2.2 d dw
    have h k (_ : M.mem k w) (s : M.SuccessorOf d k) := empty k s.predecessor_mem
    exact (((a d u).mp du).2.2 h).symm.trans (((b d u).mp du).2.2 h)

set_predicate GhProbe / ghProbe_m (w R L G c k d) in M :=
  ⟪∃ p ∈ R, GhProbeKey(w,c,k,p) ∧ ∃ v ∈ R, GhRun(L,c,p,v) ∧
    ∃ B, rd_entry0_sat_l(v,B,G) ∧ d ∈ B⟫

set_predicate GhPattern / ghPattern_m (w R N L G c d r) in M using Z, J :=
  ⟪∀ k ∈ w, GhBit(w,N,r,k) ↔ GhProbe(w,R,L,G,c,k,d)⟫

include real ad dc np in
set_option maxHeartbeats 1500000 in
theorem gh_escape_exists (ord : M.IsOrdinal η) (inj : M.IsSetInjectionFromTo J H D η)
    (L G c : M.Domain) :
    ∃ r, M.mem r R ∧ ∀ d, M.mem d D → ¬ GhPattern Z w R N L G c d r := by
  obtainₛ C,un := ⟪η ∪ R⟫
  obtainₛ T,_rel,read := ⟪i,r ∈ C | r ∈ R ∧ ∃ d ∈ D, rd_entry0_sat_l(d,i,H) ∧
    GhPattern(w,R,N,L,G,c,d,r)⟫ using J
  have unique i x y (ix : Rd_entry_d i x T) (iy : Rd_entry_d i y T) : x = y := by
    obtain ⟨_,_,xr,d,_,di,h⟩ := (read i x).mp ix
    obtain ⟨_,_,yr,e,_,ei,k⟩ := (read i y).mp iy
    obtain rfl := inj.2 d e i di ei
    exact gh_bit_unique Z real np xr yr fun u uw => (h u uw).trans (k u uw).symm
  obtain ⟨r,rr,miss⟩ := gh_no_real_list Z real ad dc ord unique
  refine ⟨r,rr,fun d dd h => ?_⟩
  obtain ⟨i,ie,di⟩ := inj.1.2.2 d dd
  exact miss ⟨i,ie,(read i r).mpr ⟨(un i).mpr (.inl ie),(un r).mpr (.inr rr),rr,d,dd,di,h⟩⟩

#print axioms gh_bit_unique
#print axioms gh_probe_key
#print axioms gh_probe_key_unique
#print axioms gh_probe_key_decode
#print axioms gh_escape_exists
end UltimateL.Intro.RankMarker
