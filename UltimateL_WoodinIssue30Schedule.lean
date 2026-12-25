import UltimateL_WoodinIssue30RequestFamily
/-!
# Simultaneous bounded capture and full dense-below coverage

An internal directed set, meeting all tasks for the one K and W from
the small-factor construction.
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


structure Meeting (Q : D.right.Domain) (B : D.left.Domain) (J : M.Domain) : Prop where
  valid : ∀ z, M.mem z J → ∃ (a P : D.left.Domain) (H : M.Domain),
    KPair_d M z P.val H ∧ s.Front a P H
  live : ∃ z, M.mem z J
  directed : ∀ z u, M.mem z J → M.mem u J → ∃ r, M.mem r J ∧
    Lengthens (M:=M) r z ∧ Lengthens (M:=M) r u
  served : ∀ (a : D.left.Domain) (x : M.Domain) (p E : D.left.Domain),
    D.left.mem a s.stages.l → M.mem x Q.val → D.left.mem p B →
    ∃ (z : M.Domain) (β P : D.left.Domain) (H : M.Domain), M.mem z J ∧
      KPair_d M z P.val H ∧ s.Front β P H ∧ D.left.mem a β ∧ ReadsReal D s.native H x ∧
      D.left.mem p P ∧
      (DenseFrom B E p → M.mem p.val H → ∃ r, D.left.mem r E ∧ M.mem r.val H)

set_option maxHeartbeats 1500000 in
theorem schedule (hw : M.IsOmega w) (q : OnStages Φ) (test : ordinaryQ ∈ Φ)
    (cx : M.CardinalLessOrEqual I X w) (cy : M.CardinalLessOrEqual I Y w)
    (tasks : Schedulable s.native D.wLeft s.stages.l)
    {A B S : D.left.Domain} (whole : Standard s.native D.wLeft s.stages.l A B S)
    {Q : D.right.Domain}
    (act : Formula.satisfies
      (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m)
    (real : ∀ x, M.mem x Q.val ↔ Fn0_d (M:=M) w w x ∧ s.ByTable x) :
    ∃ J, s.Meeting Q B J := by
  have native := s.native
  obtainₛ L,sq := ⟪D.wLeft ×ₖ D.wLeft⟫
  obtain ⟨T,agenda⟩ := s.agenda hw cx cy Q B
  obtain ⟨U,valid⟩ := s.fronts hw q test
  obtain ⟨R,ord⟩ := s.front_order valid
  obtain ⟨V,f,fn,law⟩ := request_family (C:=C) D.W D.P s.stages.l.val s.G w L.val B.val T U
  have init : ∃ z, M.mem z U := by
    obtain ⟨a,P,H,front⟩ := s.start hw q
    obtain ⟨z,pair⟩ := I.total P.val H
    exact ⟨z,(valid z).mpr ⟨a,P,H,pair,front⟩⟩
  have dense t E (read : Entry_d M t E f) : Dense_set_d M U R U E := by
    obtain ⟨a,x,p,F,al,xq,pb,code⟩ := (agenda.2 t).mp (fn.input_mem_of_pairMember read)
    have step := law t E read
    have ne z (hz : M.mem z U) : z ≠ U := by
      intro e
      subst z
      exact KP.mem_irrefl_d k U hz
    refine ⟨fun z hz => ⟨((step z).mp hz).1,ne _ ((step z).mp hz).1⟩,?_⟩
    intro z hz _
    obtain ⟨α,P,H,pair,front⟩ := (valid z).mp hz
    obtain ⟨rx,tab⟩ := (real x).mp xq
    obtain ⟨β,P',H',next,ab,later,cut,accept,below,hit⟩ :=
      s.service hw q tasks whole front al rx tab pb F
    obtain ⟨u,pair'⟩ := I.total P'.val H'
    have hu := (valid u).mpr ⟨β,P',H',pair',next⟩
    exact ⟨u,⟨hu,ne _ hu,(ord.below u z).mpr ⟨hu,hz,_,_,_,_,pair',pair,
      s.inside front next ab,cut⟩⟩,(step u).mpr ⟨hu,(s.handled_iff hw q test sq (B:=B) code).mpr
        ⟨β,P',H',pair',next,later,accept,below,hit⟩⟩⟩
  obtain ⟨J,sub,live,dir,meet⟩ :=
    countable_select C hw ord.order agenda.1 (agenda.inhabited hw q act whole) init fn dense
  refine ⟨J,fun z h => (valid z).mp (sub _ h),live,?_,?_⟩
  · intro z u hz hu
    obtain ⟨r,hr,rz,ru⟩ := dir _ _ hz hu
    exact ⟨r,hr,((ord.below _ _).mp rz).2.2,((ord.below _ _).mp ru).2.2⟩
  · intro a x p E al xq pb
    obtain ⟨t,code⟩ := task_exists (C:=C) a.val x p.val E.val
    have ht := (agenda.2 t).mpr ⟨a,x,p,E,al,xq,pb,code⟩
    obtain ⟨U',_,read⟩ := fn.2.2 t ht
    obtain ⟨z,hz,z'⟩ := meet t U' read
    obtain ⟨β,P,H,h⟩ := (s.handled_iff hw q test sq (B:=B) code).mp ((law t U' read z).mp z').2
    exact ⟨z,β,P,H,hz,h⟩

end SmallFactor
#print axioms SmallFactor.schedule
end UltimateL.Intro.WeakCollapse.Steel66
