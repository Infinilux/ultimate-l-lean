import UltimateL_WoodinGHBadUnionSlotNorm

/-! The union of the tagged strict truncations is a genuine set.  If a good
seed names that union, it has a norm onto the endpoint. For any witnessed bad
union there is a slot norm whose tagged union is provably NOT presented.
This does not assert that such a failure exists, nor that the union cannot
belong to a presented-parameter seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhTaggedCutAt / ghTaggedCutAt_m (w R η F i p) in M using Z, Z.1, J :=
  ⟪∃ x ∈ R, ∃ y ∈ R, GhSplit(w,p,x,y) ∧ GhCutLess(η,F,i,x,y)⟫

set_option maxHeartbeats 1500000 in
theorem gh_canonical_exit_master {w R θ κ η F : M.Domain} (real : Baire_d J w R)
    (ok : M.IsOrdinal κ) (ord : M.IsOrdinal η) (le : M.MemberSubset κ η)
    (each : ∀ i, M.mem i κ → ∃ Y, GhPresented Z w R θ Y ∧ ∀ p, M.mem p R →
      ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y → (M.mem p Y ↔ GhCutLess (M:=M) η F i x y)) :
    ∃ W C, GhIndexUnion (M:=M) R W κ C ∧
      (∀ i, M.mem i κ → ∀ Y, GhIndexCell (M:=M) R W i Y → GhPresented Z w R θ Y) ∧
      (∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
        (M.mem p C ↔ GhLimitCompare (M:=M) κ η F x y)) := by
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,edges := ⟪i,p ∈ V | GhTaggedCutAt(w,R,η,F,i,p)⟫ using J
  obtain ⟨C,uc⟩ := gh_index_union Z R W κ
  have edge i (ik : M.mem i κ) p (pr : M.mem p R) x (xr : M.mem x R) y (yr : M.mem y R)
      (sp : GhSplit Z w p x y) : Rd_entry_d i p W ↔ GhCutLess (M:=M) η F i x y := by
    refine (edges _ _).trans ((and_iff_right ((un _).mpr (.inl ik))).trans
      ((and_iff_right ((un _).mpr (.inr pr))).trans ⟨?_,fun h => ⟨x,xr,y,yr,sp,h⟩⟩))
    rintro ⟨u,_,v,_,sp',h⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
    exact h
  refine ⟨W,C,uc,?_,?_⟩
  · intro i ik Y cell
    obtain ⟨B,pres,test⟩ := each i ik
    obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
    have subB : M.MemberSubset B R := by
      obtain ⟨_,_,_,_,_,_,acc⟩ := pres
      exact fun p pb => ((acc p).mp pb).1
    have eq : Y = B := Z.1.eq_of_same_members _ _ fun p => by
      by_cases pr : M.mem p R
      · have pf := fn0_of_function_l K ((real.2 p).mp pr)
        have lr := (real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf))
        have rr := (real.2 _).mpr (fn0_function_l K (co.2.1.2.2 p pf))
        exact (cell p).trans ((and_iff_right pr).trans ((edge i ik p pr _ lr _ rr (split p pf)).trans
          (test p pr _ lr _ rr (split p pf)).symm))
      · exact ⟨fun py => (pr ((cell _).mp py).1).elim,fun pb => (pr (subB p pb)).elim⟩
    exact eq ▸ pres
  · intro p pr x xr y yr sp
    refine (uc p).trans ((and_iff_right pr).trans (Iff.trans ?_ (gh_limit_cut_of_earlier Z ord ok le)))
    exact ⟨fun ⟨i,ik,h⟩ => ⟨i,ik,(edge i ik p pr x xr y yr sp).mp h⟩,
      fun ⟨i,ik,h⟩ => ⟨i,ik,(edge i ik p pr x xr y yr sp).mpr h⟩⟩

set_option maxHeartbeats 1400000 in
theorem gh_master_not_presented_of_bad_support {w R θ κ η F C A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (top : M.mem κ η) (onto : M.IsSetSurjectiveOnto J F R η)
    (dom : ∀ x, M.mem x A ↔ M.mem x R ∧ ∃ i, M.mem i κ ∧ Rd_entry_d x i F)
    (miss : ¬ GhPresented Z w R θ A)
    (test : ∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
       (M.mem p C ↔ GhLimitCompare (M:=M) κ η F x y)) : ¬ GhPresented Z w R θ C := by
  intro pres
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  have pc : GhPointclass Z w R θ (fun p => GhLimitCompare (M:=M) κ η F (l p) (r p)) :=
    ⟨C,pres,fun p pf => test p ((real.2 _).mpr (fn0_function_l K pf)) _
      ((real.2 _).mpr (fn0_function_l K (co.1.2.2 p pf))) _
      ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 p pf))) (split p pf)⟩
  apply miss
  apply gh_presented_of_pc Z real (fun x xa => ((dom x).mp xa).1)
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=GhLimitCompare (M:=M) κ η F) pc)
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  constructor
  · rintro ⟨_,_,i,ik,xi,_⟩
    exact (dom x).mpr ⟨xr,i,ik,xi⟩
  · intro xa
    obtain ⟨_,i,ik,xi⟩ := (dom x).mp xa
    obtain ⟨y,yr,yk⟩ := onto κ top
    exact ⟨y,yr,i,ik,xi,κ,top,yk,ik⟩

set_option maxHeartbeats 1800000 in
theorem gh_bad_union_has_nonpresented_cut_master {w R θ κ W A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (parts : ∀ i, M.mem i κ → ∀ E, GhIndexCell (M:=M) R W i E → GhPresented Z w R θ E)
    (union : GhIndexUnion (M:=M) R W κ A) (miss : ¬ GhPresented Z w R θ A) :
    ∃ η F U C, M.SuccessorOf η κ ∧ M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η ∧
      (∀ x, M.mem x A ↔ M.mem x R ∧ ∃ i, M.mem i κ ∧ Rd_entry_d x i F) ∧
      GhIndexUnion (M:=M) R U κ C ∧
      (∀ i, M.mem i κ → ∀ Y, GhIndexCell (M:=M) R U i Y → GhPresented Z w R θ Y) ∧
      (∀ p, M.mem p R → ∀ x, M.mem x R → ∀ y, M.mem y R → GhSplit Z w p x y →
        (M.mem p C ↔ GhLimitCompare (M:=M) κ η F x y)) ∧ ¬ GhPresented Z w R θ C := by
  obtain ⟨η,F,ord,s,fn,sur,dom,cuts⟩ := gh_bad_union_full_slot_norm Z real ad dc th ok small parts union miss
  obtain ⟨U,C,u,each,test⟩ := gh_canonical_exit_master Z real ok ord (fun i ik => (s i).mpr (.inl ik)) cuts
  exact ⟨η,F,U,C,s,fn,sur,dom,u,each,test,gh_master_not_presented_of_bad_support Z real ad dc th s.predecessor_mem sur dom miss test⟩

#print axioms gh_canonical_exit_master
#print axioms gh_bad_union_has_nonpresented_cut_master
end UltimateL.Intro.RankMarker
