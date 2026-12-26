import UltimateL_WoodinGHLocalThread

/-! Complementation as a local operation on arbitrary presentations.
The output is again coherent everywhere and also has a homogeneous
tree. Neither the input nor its individual rows need be OD. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded

set_predicate GhAt / ghAt_m (w x F N) in M :=
  ⟪∀ n U, rd_entry0_sat_l(n,U,N) ↔ n ∈ w ∧ PrefixMeasureRow_d(w,x,F,n,U)⟫

set_predicate GhAccept / ghAccept_m (w P F x) in M :=
  ⟪∃ N, GhAt(w,x,F,N) ∧ GhThreadLaw(w,P,N)⟫

set_predicate GhPresentation / ghPresentation_m (w P I F) in M :=
  ⟪(∃ C, Fn0_d(I,C,F)) ∧ GhRowLaw(w,P,F) ∧
    ∀ x, Fn0_d(w,w,x) → ∀ N, GhAt(w,x,F,N) → GhCoherentLaw(P,N)⟫

theorem gh_accept_iff {w P F x N : M.Domain} (h : GhAt (M := M) w x F N) :
    GhAccept (M := M) w P F x ↔ GhJointThread (M := M) w P N := by
  refine ⟨?_,fun t => ⟨N,h,t⟩⟩
  rintro ⟨R,r,t⟩ C A fn large
  exact t C A fn fun n E ne => by
    obtain ⟨U,nu,eu⟩ := large n E ne
    exact ⟨U,(r n U).mpr ((h n U).mp nu),eu⟩

set_option maxHeartbeats 1900000 in
set_predicate GhLocalOutput / ghLocalOutput_m (w P I Q H κ F p A) in M using Z, Z.1, J :=
  ⟪GhPresentation(w,p,I,A) ∧
    (∀ s U, rd_entry0_sat_l(s,U,A) ↔ s ∈ I ∧ GhFlipRow(w,P,Q,H,κ,F,p,s,U)) ∧
    (∀ x, Fn0_d(w,w,x) → (GhAccept(w,p,A,x) ↔ ¬ GhAccept(w,P,F,x))) ∧
    ∃ D B S, Formula.satisfies_isCartesianProduct_iff(D,w,p) ∧ fseq_space_sat_l(w,D,B) ∧
      Tree_d(B,S) ∧ GhLabelTree(w,P,κ,Q,H,F,p,D,B,S) ∧ GhHomLaw(w,p,D,B,S,A) ∧
      ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,D,B,S,x) ↔ GhAccept(w,p,A,x))⟫

set_option maxHeartbeats 2000000 in
theorem gh_partial_flip {ω P Q H I κ F p : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d J ω)
    (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
    (ord : M.IsOrdinal P) (pk : M.mem P κ) (index : Fseq_space_d J ω ω I)
    (pair : M.IsCartesianProduct J Q ω P) (space : Fseq_space_d J ω Q H)
    {C : M.Domain} (tab : Fn0_d I C F) (rows : GhRowLaw (M := M) ω P F) (alpha : GhAlphabet Z ω P κ F p) :
    ∃ A, GhPresentation (M := M) ω p I A ∧
      (∀ x, Fn0_d ω ω x → (∀ N, GhAt (M := M) ω x F N → GhCoherentLaw (M := M) P N) →
        (GhAccept (M := M) ω p A x ↔ ¬ GhAccept (M := M) ω P F x)) ∧
      (GhPresentation (M := M) ω P I F → GhLocalOutput Z ω P I Q H κ F p A) := by
  let test x := GhAccept (M := M) ω P F x
  let valid x := ∀ N, GhAt (M := M) ω x F N → GhCoherentLaw (M := M) P N
  have ok := reg.isCardinal.1
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z ord
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z ω (ob_parameter_l Z ω) (ob_ordinal_l Z ω ord) pair)
  have oh := gh_words_od Z hw oQ space
  obtainₛ D,prod := ⟪ω × p⟫ using J
  obtain ⟨B,bs⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨S,st,label⟩ := gh_label_tree Z ω P κ Q H F p D B
  obtain ⟨_,L,lf,_,src⟩ := gh_sources Z hw ok index oi oP oQ oh
  obtain ⟨_,J₀,ef,maps⟩ := gh_plain_maps Z hw wk index tab alpha (T := H) (Q := Q)
  have assign := gh_stage_assignments Z hw wk reg weak ord pk index tab alpha src maps lf ef
  obtain ⟨V,A,af,_,read⟩ := gh_club_table Z hw wk reg assign
  have sound x (xf : Fn0_d ω ω x) (v : valid x) (pos : Tp_projection_d J ω ω D B S x) : ¬ test x := by
    intro yes
    obtain ⟨N,nf,r⟩ := gh_normalized_prefix_tower Z hw index tab xf
    have coh := v N r
    have comp := (gh_accept_iff (P := P) r).symm
    exact gh_bare_sound Z hw dc pair space rows nf xf r coh (comp.mpr yes) prod bs label pos
  have lift x (xf : Fn0_d ω ω x) (v : valid x) (neg : ¬ test x) N
      (r : ∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x A n U) :
      Tp_projection_d J ω ω D B S x ∧ Nonempty (GhFullBranchLift ω p D B S x N κ) := by
    obtain ⟨M₀,mf,q⟩ := gh_normalized_prefix_tower Z hw index tab xf
    have coh := v M₀ q
    have comp := (gh_accept_iff (P := P) q).symm
    have filters n U (nu : Rd_entry_d n U M₀) :
        ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ := M) X U := by
      obtain ⟨nw,s,sf,_,su⟩ := (q n U).mp nu
      obtain ⟨X,xs,u,_⟩ := rows s n U nw sf su
      exact ⟨X,xs,u.1⟩
    obtain ⟨T,tree,along,no⟩ := gh_failed_tree Z hw mf filters coh pair space xf q (neg ∘ comp.mp)
    exact gh_thin_lift Z hw wk reg weak ord pk index tab alpha src maps along assign tree xf
      pair space prod bs label no read r
  have ultra s n U (_ : M.mem n ω) (sf : Fn0_d n ω s) (su : Rd_entry_d s U A) :
      ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U := by
    obtain ⟨X,xs,u,_⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
    exact ⟨X,xs,u⟩
  have equiv x (xf : Fn0_d ω ω x) (v : valid x) :
      GhAccept (M := M) ω p A x ↔ ¬ test x := by
    obtain ⟨N,_,r⟩ := gh_normalized_prefix_tower Z hw index af xf
    refine (gh_accept_iff r).trans ⟨fun h => sound x xf v
      (gh_local_path Z hw reg tab maps assign xf read r dc af space prod bs label h),?_⟩
    intro neg
    obtain ⟨a⟩ := (lift x xf v neg N r).2
    refine gh_full_measure_gives_joint_thread Z wk a.toGhFullTowerLift ?_
    intro n U nu
    obtain ⟨nw,s,sf,_,su⟩ := (r n U).mp nu
    exact ultra s n U nw sf su
  have pres : GhPresentation (M := M) ω p I A := by
    refine ⟨⟨V,af⟩,?_,fun x xf _ r =>
      gh_local_coherent Z hw wk reg index tab alpha src maps assign xf read r⟩
    intro s n U _ sf su
    obtain ⟨X,xs,u,c⟩ := gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
    exact ⟨X,xs,u,gh_row_cc wk u c⟩
  refine ⟨A,pres,equiv,?_⟩
  intro input
  have good x (xf : Fn0_d ω ω x) : valid x := input.2.2 x xf
  refine ⟨pres,?_,fun x xf => equiv x xf (good x xf),D,B,S,prod,bs,st,label,?_,?_⟩
  · exact fun s U => (read s U).trans (and_congr_right (gh_local_read src maps))
  · exact gh_strong_homogeneity_of_full_lifts Z hw wk index af bs ultra
      (fun x xf xp N _ r => (lift x xf (good x xf) (sound x xf (good x xf) xp) N r).2)
  · intro x xf
    refine Iff.trans ⟨sound x xf (good x xf),?_⟩ (equiv x xf (good x xf)).symm
    intro neg
    obtain ⟨N,_,r⟩ := gh_normalized_prefix_tower Z hw index af xf
    exact (lift x xf (good x xf) neg N r).1

theorem gh_local_flip {ω P Q H I κ F p : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d J ω)
    (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ) (weak : GhWeakPartition Z ω κ)
    (ord : M.IsOrdinal P) (pk : M.mem P κ) (index : Fseq_space_d J ω ω I)
    (pair : M.IsCartesianProduct J Q ω P) (space : Fseq_space_d J ω Q H)
    (input : GhPresentation (M := M) ω P I F) (alpha : GhAlphabet Z ω P κ F p) :
    ∃ A, GhLocalOutput Z ω P I Q H κ F p A := by
  obtain ⟨_,tab⟩ := input.1
  obtain ⟨A,_,_,out⟩ := gh_partial_flip Z hw dc wk reg weak ord pk index pair space tab input.2.1 alpha
  exact ⟨A,out input⟩

#print axioms gh_accept_iff
#print axioms gh_local_flip
#print axioms gh_partial_flip
end UltimateL.Intro.RankMarker
