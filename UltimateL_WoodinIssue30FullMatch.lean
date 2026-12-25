import UltimateL_WoodinIssue30Unite
/-!
# Both directions for the same full-length ordinary generic

The converse quantifies over every old bounded carrier and every table
read at its exact restriction. No genericity assumption on the restriction
is needed for this direction.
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


def BoundedRead (G x : M.Domain) : Prop :=
  ∃ (a A P S : D.left.Domain) (H : M.Domain), D.left.mem a s.stages.l ∧
    Standard s.native D.wLeft a A P S ∧
    (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) ∧ ReadsReal D s.native H x

def Captured (G x : M.Domain) : Prop :=
  ∀ a, D.left.mem a s.stages.l →
    ∃ (β P : D.left.Domain) (H : M.Domain), D.left.mem a β ∧ s.Front β P H ∧
      (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) ∧ ReadsReal D s.native H x

theorem read_late {Q : D.right.Domain} {B : D.left.Domain} {G x : M.Domain}
    (claim : s.AllTasks Q B G) (init : ∃ p, D.left.mem p B)
    (inh : ∃ y, M.mem y Q.val) (h : s.BoundedRead G x) : s.Captured G x := by
  obtain ⟨a,A,P,S,H,al,std,cut,read⟩ := h
  obtain ⟨p,hp⟩ := init
  obtain ⟨y,hy⟩ := inh
  intro b bl
  obtain ⟨u,au,bu⟩ := s.above_two al bl
  obtain ⟨β,R,K,f,later,ub,_⟩ := claim _ _ p B u.below hy hp
  have ord := v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1
  have ob := ord.mem f.1.1
  obtain ⟨_,_,high,_⟩ := f.1.2.2
  have sub := std.subset high (ob.transitive _ (ob.transitive _ ub _ au))
  refine ⟨β,R,K,ob.transitive _ ub _ bu,f,later,s.keep (P:=P) ?_ read⟩
  intro d
  exact (cut d).trans (and_congr_right fun dp => (later d).trans
    ⟨And.right,fun h => ⟨sub ⟨d,D.ground.trans _ P.property _ dp⟩ dp,h⟩⟩ |>.symm)

theorem read_at {G x : M.Domain} (h : s.Captured G x) : s.BoundedRead G x := by
  obtain ⟨β,P,H,_,f,cut,read⟩ := h _ s.stages.top.2.1
  obtain ⟨A,S,std,_⟩ := f.1.2.2
  exact ⟨β,A,P,S,H,f.1.1,std,cut,read⟩

structure FullMatch (Q : D.right.Domain) (A B S : D.left.Domain) (G : M.Domain) : Prop where
  whole : Standard s.native D.wLeft s.stages.l A B S
  proper : M.MemberSubset G B.val
  generic : Generic_d D.left B S B (fun p => M.mem p.val G)
  cofinal : ∀ x, M.mem x Q.val → s.Captured G x
  exact : ∀ x, M.mem x Q.val ↔ Fn0_d (M:=M) w w x ∧ s.BoundedRead G x

theorem match_full (hw : M.IsOmega w) (q : OnStages Φ) (lim : M.IsLimitOrdinal Λ)
    (test : ordinaryQ ∈ Φ) (startQ : standardQ ∈ Φ) (liftQ : prefixQ ∈ Φ)
    (cx : M.CardinalLessOrEqual I X w) (cy : M.CardinalLessOrEqual I Y w)
    {Q : D.right.Domain}
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m)
    (real : ∀ x, M.mem x Q.val ↔ Fn0_d (M:=M) w w x ∧ s.ByTable x) :
    ∃ A B S G, s.FullMatch Q A B S G := by
  obtain ⟨A,B,S,whole⟩ :=
    MapOn.has_standard (C:=C) s.ground startQ s.native D.wLeft s.stages.l
  have w' := D.ground.unique_l (s.gp D.wLeft) (D.ground.omega_l Z hw)
  have tasks := MapOn.tasks (C:=C) s.ground liftQ s.native D.wLeft s.stages.l
    (by rwa [w']) (by rwa [s.stages.parameters.2.1])
  obtain ⟨J,m⟩ := s.schedule hw q test cx cy tasks whole act real
  obtain ⟨G,sub,claim⟩ := s.unite whole m
  obtain ⟨z,hz⟩ := m.live
  obtain ⟨_,_,_,_,f⟩ := m.valid z hz
  obtain ⟨_,_,_,gen⟩ := f.1.2.2
  obtain ⟨p,hp⟩ := gen.inhabited
  have pb : D.left.mem p B := s.front_inside whole f _ (gen.proper p hp).1
  have inh := first_real Q act
  have cofinal (x) (xq : M.mem x Q.val) : s.Captured G x := by
    intro a al
    obtain ⟨β,P,H,g,cut,ab,read,_⟩ := claim a x p B al xq pb
    exact ⟨β,P,H,ab,g,cut,read⟩
  refine ⟨A,B,S,G,whole,sub,s.full_generic whole claim inh sub ⟨p,pb⟩,cofinal,?_⟩
  intro x
  constructor
  · exact fun h => ⟨((real x).mp h).1,s.read_at (cofinal x h)⟩
  · rintro ⟨rx,read⟩
    obtain ⟨_,_,_,_,g,_,r⟩ := s.read_late claim ⟨p,pb⟩ inh read _ s.stages.top.2.1
    exact (real x).mpr ⟨rx,s.sound hw q g r⟩

end SmallFactor
#print axioms SmallFactor.match_full
end UltimateL.Intro.WeakCollapse.Steel66
