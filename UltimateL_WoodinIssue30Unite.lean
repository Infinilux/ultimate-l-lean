import UltimateL_WoodinIssue30Schedule
/-!
# One actual union in M with permanent exact restrictions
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


theorem front_inside {A B S α P : D.left.Domain} {H : M.Domain}
    (whole : Standard s.native D.wLeft s.stages.l A B S) (h : s.Front α P H) :
    M.MemberSubset P.val B.val := by
  obtain ⟨_,_,st,_⟩ := h.1.2.2
  have low := (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).transitive _ h.1.1
  exact fun d hd => st.subset whole low ⟨d,D.ground.trans _ P.property _ hd⟩ hd

def AllTasks (Q : D.right.Domain) (B : D.left.Domain) (G : M.Domain) : Prop :=
  ∀ (a : D.left.Domain) (x : M.Domain) (p E : D.left.Domain),
    D.left.mem a s.stages.l → M.mem x Q.val → D.left.mem p B →
    ∃ (β P : D.left.Domain) (H : M.Domain), s.Front β P H ∧
      (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) ∧
      D.left.mem a β ∧ ReadsReal D s.native H x ∧ D.left.mem p P ∧
      (DenseFrom B E p → M.mem p.val H → ∃ r, D.left.mem r E ∧ M.mem r.val H)

theorem unite {A B S : D.left.Domain} {Q : D.right.Domain} {J : M.Domain}
    (whole : Standard s.native D.wLeft s.stages.l A B S)
    (m : s.Meeting Q B J) : ∃ G, M.MemberSubset G B.val ∧ s.AllTasks Q B G := by
  let L := B.val
  obtainₛ G,mem := ⟪d ∈ L | ∃ z ∈ J, ∃ P H, kpair0_sat_l(z,P,H) ∧ d ∈ H⟫
  have cut (z : M.Domain) (P : D.left.Domain) (H : M.Domain)
      (hz : M.mem z J) (pair : KPair_d M z P.val H) {a}
      (f : s.Front a P H) (d : M.Domain) :
      M.mem d H ↔ M.mem d P.val ∧ M.mem d G := by
    constructor
    · intro h
      have dp := f.1.2.1 d h
      exact ⟨dp,(mem d).mpr ⟨s.front_inside whole f _ dp,z,hz,_,_,pair,h⟩⟩
    · rintro ⟨dp,dg⟩
      obtain ⟨_,u,hu,U,V,r,dv⟩ := (mem d).mp dg
      obtain ⟨c,hc,cz,cu⟩ := m.directed z u hz hu
      obtain ⟨_,C',K,pk,_⟩ := m.valid c hc
      have up := (lengthens_iff (C:=C) pk r).mp cu
      have dn := (lengthens_iff (C:=C) pk pair).mp cz
      exact (dn.2 d).mpr ⟨dp,((up.2 d).mp dv).2⟩
  refine ⟨G,fun d h => ((mem d).mp h).1,?_⟩
  intro a x p E al xq pb
  obtain ⟨z,β,P,H,hz,pair,f,more⟩ := m.served a x p E al xq pb
  exact ⟨β,P,H,f,cut z P H hz pair f,more⟩

theorem full_generic {A B S : D.left.Domain} {Q : D.right.Domain} {G : M.Domain}
    (whole : Standard s.native D.wLeft s.stages.l A B S)
    (claim : s.AllTasks Q B G)
    (inh : ∃ x, M.mem x Q.val) (sub : M.MemberSubset G B.val) (init : ∃ p, D.left.mem p B) :
    Generic_d D.left B S B (fun p => M.mem p.val G) := by
  obtain ⟨x,hx⟩ := inh
  obtain ⟨p₀,h₀⟩ := init
  have room (p q : D.left.Domain) (hp : D.left.mem p B) (hq : D.left.mem q B) :
      ∃ (P R : D.left.Domain) (H : M.Domain), D.left.mem p P ∧ D.left.mem q P ∧
        Generic_d D.left P R P (fun p => M.mem p.val H) ∧
        (∀ d, M.mem d H ↔ M.mem d P.val ∧ M.mem d G) ∧
        (∀ a b, Entry_d D.left a b R ↔ D.left.mem a P ∧ D.left.mem b P ∧ D.left.MemberSubset b a) := by
    obtain ⟨_,_,_,f,_,_,_,pP,_⟩ := claim _ _ p B s.stages.top.2.1 hx hp
    obtain ⟨_,U,H,g,cut,ab,_,qU,_⟩ := claim _ _ q B f.1.1 hx hq
    obtain ⟨_,R,std,gen⟩ := g.1.2.2
    exact ⟨U,R,H,s.inside f g ab _ pP,qU,gen,cut,std.2.2⟩
  have proper (p : D.left.Domain) (h : M.mem p.val G) : D.left.mem p B := sub p.val h
  refine ⟨fun p h => ⟨proper p h,by intro e; subst p; exact KP.mem_irrefl_d s.native B (proper B h)⟩,
    ?_,?_,?_,?_⟩
  · obtain ⟨_,_,H,_,_,gen,cut,_⟩ := room p₀ p₀ h₀ h₀
    obtain ⟨p,hp⟩ := gen.inhabited
    exact ⟨p,((cut _).mp hp).2⟩
  · intro p q hp hq le
    obtain ⟨_,_,_,pP,qP,gen,cut,rel⟩ := room p q (proper p hp) hq
    have h := gen.upward p q ((cut _).mpr ⟨pP,hp⟩) qP ((rel _ _).mpr
      ⟨pP,qP,((whole.2.2 p q).mp le).2.2⟩)
    exact ((cut _).mp h).2
  · intro p q hp hq
    obtain ⟨_,_,_,pP,qP,gen,cut,rel⟩ := room p q (proper p hp) (proper q hq)
    obtain ⟨r,hr,rp,rq⟩ := gen.directed p q ((cut _).mpr ⟨pP,hp⟩) ((cut _).mpr ⟨qP,hq⟩)
    have rg := ((cut _).mp hr).2
    exact ⟨r,rg,(whole.2.2 _ _).mpr ⟨proper r rg,proper p hp,((rel r p).mp rp).2.2⟩,
      (whole.2.2 _ _).mpr ⟨proper r rg,proper q hq,((rel r q).mp rq).2.2⟩⟩
  · intro p hp E dense
    obtain ⟨_,_,_,_,cut,_,_,pP,hit⟩ := claim _ _ p E s.stages.top.2.1 hx (proper p hp)
    obtain ⟨r,re,rh⟩ := hit ((dense_from whole (proper p hp)).mpr dense) ((cut _).mpr ⟨pP,hp⟩)
    exact ⟨r,((cut _).mp rh).2,re⟩

end SmallFactor
#print axioms SmallFactor.unite
#print axioms SmallFactor.full_generic
end UltimateL.Intro.WeakCollapse.Steel66
