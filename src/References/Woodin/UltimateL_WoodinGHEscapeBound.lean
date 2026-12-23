import UltimateL_WoodinGHProbeVote

/-! Turn an escape function into a single Wadge bound for all
countably complete ultrafilters on subsets of D. A forbidden reduction
would realize the escaping graph at the code of the reduction itself. -/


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
variable (ultra : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)
    (sub : M.MemberSubset X D)
variable (esc : M.IsSetFunctionFromTo J F R R)
    (miss : ∀ c r, Rd_entry_d c r F → ∀ d, M.mem d D → ¬ GhPattern Z w R N L G c d r)

set_predicate GhEscapeDiagonal / ghEscapeDiagonal_m (w R N F B) in M using Z, J :=
  ⟪∀ p, p ∈ B ↔ p ∈ R ∧ ∃ c ∈ R, ∃ k ∈ w, GhProbeKey(w,c,k,p) ∧
    ∃ r, rd_entry0_sat_l(c,r,F) ∧ GhBit(w,N,r,k)⟫

include Z in
theorem gh_escape_diagonal (w R N F : M.Domain) : ∃ B, GhEscapeDiagonal Z w R N F B := by
  obtainₛ B,h := ⟪p ∈ R | ∃ c ∈ R, ∃ k ∈ w, GhProbeKey(w,c,k,p) ∧
    ∃ r, rd_entry0_sat_l(c,r,F) ∧ GhBit(w,N,r,k)⟫ using J
  exact ⟨B,h⟩

include real esc in
theorem gh_diagonal_bit (diag : GhEscapeDiagonal Z w R N F B) (cr : M.mem c R)
    (val : Rd_entry_d c r F) (kw : M.mem n w) (xr : M.mem x R)
    (key : GhProbeKey (M := M) w c n x) : M.mem x B ↔ GhBit Z w N r n := by
  refine ⟨?_,fun bit => (diag x).mpr ⟨xr,c,cr,n,kw,key,r,val,bit⟩⟩
  intro xb
  obtain ⟨_,b,br,j,_,key',s,bs,bit⟩ := (diag x).mp xb
  obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real cr br xr key key'
  obtain rfl := esc.1.2 _ _ _ val bs
  exact bit

include real resp ultra cc sub esc miss in
set_option maxHeartbeats 1300000 in
theorem gh_diagonal_avoids (diag : GhEscapeDiagonal Z w R N F B)
    (test : ∀ y, M.mem y A ↔ M.mem y R ∧ GhVote (M := M) G y U) :
    ¬ Reduces (M := M) w R B A := by
  rintro ⟨f,map,reduce⟩
  obtain ⟨c,cr,code⟩ := resp f map
  obtain ⟨r,_,val⟩ := esc.2.2 c cr
  have bits k (kw : M.mem k w) : GhBit Z w N r k ↔ GhDecision (M := M) w R L G c k U := by
    obtain ⟨p,pr,key⟩ := gh_probe_key Z real cr kw
    obtain ⟨v,vr,pv⟩ := map.1.2.1 p pr
    have law := gh_decision_iff Z (G := G) (U := U) real pr vr key ((code p v pr vr).mpr pv)
      (fun y yr h => (fn0_function_l K map.1).1.2 p v y pv ((code p y pr yr).mp h))
    exact (gh_diagonal_bit Z real esc diag cr val kw pr key).symm.trans
      ((reduce p pr v vr pv).trans ((test v).trans ((and_iff_right vr).trans law.symm)))
  obtain ⟨d,dx,same⟩ := gh_decisions_realized Z ultra cc bits
  exact miss c r val d (sub d dx) same

set_predicate GhVoteCode / ghVoteCode_m (R L G B U c) in M :=
  ⟪∀ y ∈ R, ¬ GhVote(G,y,U) ↔ ∃ v ∈ R, GhRun(L,c,y,v) ∧ v ∈ B⟫

/- The escape diagonal is only one possible upper bound. Any set
that fails to reduce continuously to this vote gives a code. -/
include real ad resp in
theorem gh_vote_code_of_avoidance
    (avoid : ∀ A, (∀ y, M.mem y A ↔ M.mem y R ∧ GhVote (M := M) G y U) →
      ¬ Reduces (M := M) w R B A) (br : M.MemberSubset B R) :
    ∃ c, M.mem c R ∧ GhVoteCode (M := M) R L G B U c := by
  obtainₛ A,test := ⟪y ∈ R | GhVote(G,y,U)⟫
  obtainₛ C,cut := ⟪y ∈ R | y ∉ A⟫
  obtain ⟨f,map,reduce⟩ := (unary_wadge_semilinearity_of_ad Z real ad A B C
    (fun y ya => ((test y).mp ya).1) br cut).resolve_left
    (avoid A test)
  obtain ⟨c,cr,code⟩ := resp f map
  refine ⟨c,cr,fun y yr => ?_⟩
  have eq := (cut y).trans ((and_iff_right yr).trans (not_congr ((test y).trans (and_iff_right yr))))
  refine eq.symm.trans ⟨?_,?_⟩
  · intro yc
    obtain ⟨v,vr,yv⟩ := map.1.2.1 y yr
    exact ⟨v,vr,(code y v yr vr).mpr yv,(reduce y yr v vr yv).mp yc⟩
  · rintro ⟨v,vr,run,vb⟩
    exact (reduce y yr v vr ((code y v yr vr).mp run)).mpr vb

include real ad resp ultra cc sub esc miss in
theorem gh_vote_code (diag : GhEscapeDiagonal Z w R N F B) :
    ∃ c, M.mem c R ∧ GhVoteCode (M := M) R L G B U c :=
  gh_vote_code_of_avoidance Z real ad resp
    (fun _ test => gh_diagonal_avoids Z real resp ultra cc sub esc miss diag test)
    (fun p pb => ((diag p).mp pb).1)

#print axioms gh_vote_code_of_avoidance
#print axioms gh_escape_diagonal
#print axioms gh_diagonal_bit
#print axioms gh_diagonal_avoids
#print axioms gh_vote_code
end UltimateL.Intro.RankMarker
