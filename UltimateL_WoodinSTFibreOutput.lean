import UltimateL_WoodinSTBoundedOptimal

/-! The bounded formula recognizes exactly the chosen second real.
The auxiliary relation collecting all branches can be large; it is
only used to prove equivalence and never appears in the formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTPickedDigit / ghSTPickedDigit_m (H w p Q T l c i a) in M using Z, Z.1 :=
  ⟪∃ j ∈ w, i ∈ j ∧ ∃ y ∈ H, ∃ u ∈ H, GhSTBest(H,w,p,Q,T,l,c,j,y,u) ∧ rd_entry0_sat_l(i,a,y)⟫

theorem gh_st_at_delta {d} (H w p Q T l c i a : Term d) : (ghSTPickedDigit_m H w p Q T l c i a).IsDelta0 :=
  .existsMem _ (.conj (.mem ..) (.existsMem _ (.existsMem _
    (.conj (gh_st_best_delta ..) (rd_entry0_delta_l ..)))))

set_predicate GhSTPickedReal / ghSTPickedReal_m (H w p Q T l h c r) in M using Z, Z.1 :=
  ⟪∃ y ∈ H, fn0_sat_l(w,w,y) ∧ GhSTRead(w,h,y,r) ∧
    ∀ i ∈ w, ∀ a ∈ w, rd_entry0_sat_l(i,a,y) ↔ GhSTPickedDigit(H,w,p,Q,T,l,c,i,a)⟫

theorem gh_st_output_delta {d} (H w p Q T l h c r : Term d) :
    (ghSTPickedReal_m H w p Q T l h c r).IsDelta0 :=
  .existsMem _ (.conj (fn0_delta_l ..) (.conj (gh_st_read_delta ..)
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (gh_st_at_delta ..))))))

variable {H w p Q T l h c I W n x t i a r : M.Domain}
    (hw : M.IsOmega w) (lf : M.IsSetFunctionFromTo J l w w)
    (hf : M.IsSetFunctionFromTo J h w w)
    (cf : M.IsSetFunctionFromTo J c w w)
    (idn : ∀ i a, Rd_entry_d i a I ↔ M.mem i w ∧ i=a)
    (xr : ∀ y, Fn0_d w w y → M.mem y H) (tr : ∀ u, Fn0_d w p u → M.mem u H)

include hw lf cf idn xr tr in
theorem gh_st_at_row (fiber : ∀ y u, Rd_entry_d y u W ↔ GhTreeFiber Z w p Q T l c y u) (iw : M.mem i w) :
    GhSTPickedDigit (M:=M) H w p Q T l c i a ↔ GhChosenRow (M:=M) w W I I i a := by
  constructor
  · rintro ⟨j,jw,ij,y,_,u,_,best,read⟩
    exact ⟨j,jw,i,ij,(idn i i).mpr ⟨iw,rfl⟩,y,u,
      (gh_st_best Z hw lf cf idn xr tr fiber).mp best,read⟩
  rintro ⟨j,jw,k,kj,ki,y,u,best,read⟩
  obtain rfl := ((idn _ _).mp ki).2
  have br := ((fiber y u).mp best.1).1
  exact ⟨j,jw,kj,y,xr y br.1,u,tr u br.2.1,
    (gh_st_best Z hw lf cf idn xr tr fiber).mpr best,read⟩

include hw lf hf cf idn xr tr in
set_option maxHeartbeats 1200000 in
theorem gh_st_output_iff (rf : M.IsSetFunctionFromTo J r w w)
    (pick : GhFiberPick Z w p Q T l I I c x) :
    GhSTPickedReal (M:=M) H w p Q T l h c r ↔ Re_d J h x r := by
  obtain ⟨⟨_,br,_⟩,W,_,fiber,first⟩ := pick
  have xf := br.1
  have rows i (iw : M.mem i w) a :
      Rd_entry_d i a x ↔ GhSTPickedDigit (M:=M) H w p Q T l c i a :=
    (first i a).trans ((and_iff_right iw).trans (gh_st_at_row Z hw lf cf idn xr tr fiber iw).symm)
  constructor
  · rintro ⟨y,_,yf,read,atRow⟩
    have eq : y=x := by
      apply (fn0_function_l K yf).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K xf).1.1
      intro i b
      constructor
      · intro ib
        obtain ⟨iw,bw⟩ := yf.bound_l ib
        exact (rows i iw b).mpr ((atRow i iw b bw).mp ib)
      intro ib
      obtain ⟨iw,bw⟩ := xf.bound_l ib
      exact (atRow i iw b bw).mpr ((rows i iw b).mp ib)
    subst y
    exact (gh_st_read Z hf rf xf).mp read
  exact fun read => ⟨x,xr x xf,xf,(gh_st_read Z hf rf xf).mpr read,fun i iw b _ => rows i iw b⟩

#print axioms gh_st_output_delta
#print axioms gh_st_output_iff
end UltimateL.Intro.RankMarker
