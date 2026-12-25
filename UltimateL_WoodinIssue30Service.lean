import UltimateL_WoodinIssue30StartFront
/-!
# Simultaneous one-step requirements for Steel 6.5

The old coordinate, target real and dense-below obligation are all
satisfied in one later prefix. Even the negative decision is permanent.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
namespace SmallFactor
variable (s : SmallFactor D Λ V b R ψ)


theorem inside {α P β Q : D.left.Domain} {H K : M.Domain}
    (h : s.Front α P H) (k' : s.Front β Q K) (ab : D.left.mem α β) :
    M.MemberSubset P.val Q.val := by
  obtain ⟨_,_,lo,_⟩ := h.1.2.2
  obtain ⟨_,_,hi,_⟩ := k'.1.2.2
  have ob := (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).mem k'.1.1
  have sub := lo.subset hi (ob.transitive α ab)
  exact fun d hd => sub ⟨d,D.ground.trans _ P.property _ hd⟩ hd

theorem service (hw : M.IsOmega w) (q : OnStages Φ)
    (tasks : Schedulable s.native D.wLeft s.stages.l)
    {A B S P α a p : D.left.Domain} {H x : M.Domain}
    (whole : Standard s.native D.wLeft s.stages.l A B S)
    (front : s.Front α P H) (al : D.left.mem a s.stages.l)
    (real : Fn0_d (M:=M) w w x) (tab : s.ByTable x) (hp : D.left.mem p B) (E : D.left.Domain) :
    ∃ β P' H', s.Front β P' H' ∧ D.left.mem α β ∧ D.left.mem a β ∧
      (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d H') ∧ ReadsReal D s.native H' x ∧
      D.left.mem p P' ∧
      (DenseFrom B E p → M.mem p.val H' → ∃ r, D.left.mem r E ∧ M.mem r.val H') := by
  obtain ⟨b,bl,X,U,T,short,pu⟩ := (tasks _ _ _ whole).1 p hp
  obtain ⟨l,al',bl'⟩ := s.above_two al bl
  obtain ⟨β,Q,K,mid,ab,lb,cut,read⟩ := s.capture hw q front l.below real tab
  have ord := v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1
  have ob := ord.mem mid.1.1
  have aβ := ob.transitive _ lb _ al'
  obtain ⟨_,_,lo,_⟩ := mid.1.2.2
  have pq := short.subset lo (ob.transitive b (ob.transitive _ lb _ bl')) p pu
  by_cases need : DenseFrom B E p ∧ M.mem p.val K
  · obtain ⟨γ,R,L,last,bc,later,r,rd,hit⟩ := s.accept hw q tasks whole mid need.2 need.1
    have oc := ord.mem last.1.1
    have pq' := s.inside front mid ab
    have qr := s.inside mid last bc
    refine ⟨γ,R,L,last,oc.transitive _ bc _ ab,oc.transitive _ bc _ aβ,?_,
      s.keep later read,qr _ pq,fun _ _ => ⟨r,rd,hit⟩⟩
    intro d
    exact (cut d).trans (and_congr_right fun h => (later d).trans
      ⟨And.right,fun h' => ⟨pq' _ h,h'⟩⟩)
  · exact ⟨β,Q,K,mid,ab,aβ,cut,read,pq,fun d h => (need ⟨d,h⟩).elim⟩

end SmallFactor
#print axioms SmallFactor.service
end UltimateL.Intro.WeakCollapse.Steel66
