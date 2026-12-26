import UltimateL_WoodinGHSwitchTower

/-! Operations with common input space. Uniform continuity refers to
the internal enumeration and its internal natural numbers. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

set_predicate GhContinuousMap / ghContinuousMap_m (w θ I X p T E) in M using Z, Z.1, J :=
  ⟪GhTransform(w,θ,I,X,p,T,E) ∧ GhUniformRead(w,T)⟫

def GhComputes (w θ I X : M.Domain) (test : M.Domain → M.Domain → Prop) : Prop :=
  ∃ p T E, GhContinuousMap Z w θ I X p T E ∧ ∀ F A, Rd_entry_d F A T →
    ∀ x, Fn0_d w w x → (GhAccept (M := M) w p A x ↔ test F x)

theorem gh_operation_out (tr : GhContinuousMap Z w θ I X p T E)
    (fa : Rd_entry_d F A T) : GhPresentation (M := M) w p I A :=
  (tr.1.2.2.2.2.2 F A fa).2

theorem gh_operation_value (tr : GhContinuousMap Z w θ I X p T E)
    (fx : M.mem F X) : ∃ A, Rd_entry_d F A T := by
  obtain ⟨_,tf⟩ := tr.1.2.2.1
  obtain ⟨A,_,fa⟩ := tf.2.1 F fx
  exact ⟨A,fa⟩

include real ad dc th index ox cover in
theorem gh_operation_chain (left : GhContinuousMap Z w θ I X p T E)
    (fam : GhFamily (M := M) w p I E H)
    (right : GhContinuousMap Z w θ I H q U L) :
    ∃ V B, GhContinuousMap Z w θ I X q V B ∧
      ∀ F W, Rd_entry_d F W V ↔ GhViaTable (M := M) T U F W := by
  obtain ⟨B,V,tr,read⟩ := gh_compose Z real ad dc th index ox cover left.1 fam right.1
  exact ⟨V,B,⟨tr,gh_uniform_chain left.2 right.2 read⟩,read⟩

include real ad dc th index ox cover in
set_option maxHeartbeats 1500000 in
theorem gh_negate_above (op : GhComputes Z w θ I X test) :
    ∃ b, M.mem b θ ∧ ∀ r, M.mem r θ → M.MemberSubset b r →
      ∃ V B, GhContinuousMap Z w θ I X r V B ∧ ∀ F W, Rd_entry_d F W V →
        ∀ x, Fn0_d w w x → (GhAccept (M := M) w r W x ↔ ¬ test F x) := by
  obtain ⟨p,T,E,tr,law⟩ := op
  have pt := tr.1.1
  have ne := tr.1.2.2.2.1
  have oi := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) index
  obtain ⟨Y,oy,fam⟩ := gh_family Z real.1 (th.1.mem pt) oi ne.1
  obtain ⟨b,bt,more⟩ := gh_flip_graph_above Z real ad dc th pt index ne oy fam
  refine ⟨b,bt,?_⟩
  intro r rt br
  obtain ⟨U,C,uf,ou,flip,loc⟩ := more r rt br
  obtain ⟨D,cv⟩ := gh_transform Z real ad dc th index rt uf ou
    (gh_family_cover Z real ad th index ne fam) (fun A B ab => (flip A B ab).1)
  obtain ⟨V,B,g,read⟩ := gh_operation_chain Z real ad dc th index ox cover tr fam
    ⟨cv,gh_local_uniform loc⟩
  refine ⟨V,B,g,?_⟩
  intro F W fw x xf
  obtain ⟨A,fa,aw⟩ := (read F W).mp fw
  exact ((flip A W aw).2.2 x xf).trans (not_congr (law F A fa x xf))

include real ad dc th index ox cover in
theorem gh_negate (op : GhComputes Z w θ I X test) :
    GhComputes Z w θ I X (fun F x => ¬ test F x) := by
  obtain ⟨r,rt,more⟩ := gh_negate_above Z real ad dc th index ox cover op
  exact ⟨r,more r rt (fun _ h => h)⟩

include real ad dc th index ox cover in
theorem gh_universal (oj : Od_d J₀) (op : GhComputes Z w θ I X test) :
    GhComputes Z w θ I X (fun F x =>
      ∀ y, Fn0_d w w y → GhClosedPair (M := M) w J₀ x y → test F y) := by
  obtain ⟨p,T,E,tr,law⟩ := op
  obtain ⟨Y,q,U,L,N,_,fam,cv,_,sch,fin,all⟩ :=
    gh_forall_map Z real ad dc th tr.1.1 index tr.1.2.2.2.1 oj
  have uni := gh_finite_uniform Z index real.1 sch fin
    (fun F A fa => ⟨L,(cv.2.2.2.2.2 F A fa).1⟩)
  obtain ⟨V,B,g,read⟩ := gh_operation_chain Z real ad dc th index ox cover tr fam ⟨cv,uni⟩
  refine ⟨q,V,B,g,?_⟩
  intro F W fw x xf
  obtain ⟨A,fa,aw⟩ := (read F W).mp fw
  exact (all A W aw x xf).trans (forall_congr' fun y => forall_congr' fun yf =>
    forall_congr' fun _ => law F A fa y yf)

include real ad dc th index ox cover in
theorem gh_existential (oj : Od_d J₀) (op : GhComputes Z w θ I X test) :
    GhComputes Z w θ I X (fun F x =>
      ∃ y, Fn0_d w w y ∧ GhClosedPair (M := M) w J₀ x y ∧ test F y) := by
  obtain ⟨p,T,E,tr,law⟩ := op
  obtain ⟨Y,q,U,L,N,_,fam,cv,_,sch,fin,ex⟩ :=
    gh_exists_map Z real ad dc th tr.1.1 index tr.1.2.2.2.1 oj
  have uni := gh_finite_uniform Z index real.1 sch fin
    (fun F A fa => ⟨L,(cv.2.2.2.2.2 F A fa).1⟩)
  obtain ⟨V,B,g,read⟩ := gh_operation_chain Z real ad dc th index ox cover tr fam ⟨cv,uni⟩
  refine ⟨q,V,B,g,?_⟩
  intro F W fw x xf
  obtain ⟨A,fa,aw⟩ := (read F W).mp fw
  exact ((ex A W aw).2 x xf).trans (exists_congr fun y => and_congr_right fun yf =>
    and_congr_right fun _ => law F A fa y yf)

#print axioms gh_operation_out
#print axioms gh_operation_value
#print axioms gh_operation_chain
#print axioms gh_negate_above
#print axioms gh_negate
#print axioms gh_universal
#print axioms gh_existential
end UltimateL.Intro.RankMarker
