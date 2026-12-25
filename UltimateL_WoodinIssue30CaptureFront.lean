import UltimateL_WoodinIssue30ActualPrefix
/-!
# One and the same W-prefix captures the requested K real above any old height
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


theorem above_one {a : D.left.Domain} (ha : D.left.mem a s.stages.l) :
    ∃ u : s.stages.Stage, D.left.mem a u.height := by
  obtain ⟨d,dl,ad,wd,low⟩ := s.stages.cofinal a ha
  obtain ⟨U,Q,R,rk,o,g⟩ := s.stages.below d dl wd
  exact ⟨⟨d,U,Q,R,dl,wd,rk,o,low U rk,g (low U rk)⟩,ad⟩

theorem above_two {a b : D.left.Domain}
    (ha : D.left.mem a s.stages.l) (hb : D.left.mem b s.stages.l) :
    ∃ u : s.stages.Stage, D.left.mem a u.height ∧ D.left.mem b u.height := by
  have ord := v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1
  rcases ord.wellOrder.linear.compare a ha b hb with eq|ab|ba
  · obtain ⟨u,au⟩ := s.above_one ha
    exact ⟨u,au,s.native.1.eq_of_same_members _ _ eq ▸ au⟩
  · obtain ⟨u,bu⟩ := s.above_one hb
    exact ⟨u,(ord.mem u.below).transitive _ bu _ ab,bu⟩
  · obtain ⟨u,au⟩ := s.above_one ha
    exact ⟨u,au,(ord.mem u.below).transitive _ au _ ba⟩

theorem room {a b : D.left.Domain}
    (ha : D.left.mem a s.stages.l) (hb : D.left.mem b s.stages.l)
    (r l : s.stages.Stage) :
    ∃ u : s.stages.Stage, D.left.mem a u.height ∧ D.left.mem b u.height ∧
      D.left.mem r.height u.height ∧ D.left.mem l.height u.height := by
  obtain ⟨i,ai,bi⟩ := s.above_two ha hb
  obtain ⟨j,rj,lj⟩ := s.above_two r.below l.below
  obtain ⟨u,iu,ju⟩ := s.above_two i.below j.below
  have ord := v_ordinal_l (kp_pair_l s.native) u.rank
  exact ⟨u,ord.transitive _ iu _ ai,ord.transitive _ iu _ bi,
    ord.transitive _ ju _ rj,ord.transitive _ ju _ lj⟩

theorem capture (hw : M.IsOmega w) (q : OnStages Φ)
    {α P a : D.left.Domain} {H x : M.Domain}
    (front : s.Front α P H) (bound : D.left.mem a s.stages.l)
    (real : Fn0_d (M:=M) w w x) (tab : s.ByTable x) :
    ∃ β P' H', s.Front β P' H' ∧ D.left.mem α β ∧ D.left.mem a β ∧
      (∀ p, M.mem p H ↔ M.mem p P.val ∧ M.mem p H') ∧ ReadsReal D s.native H' x := by
  obtain ⟨old,r,rh⟩ := front
  obtain ⟨l,A,prod,lx⟩ := tab
  obtain ⟨u,au,bu,ru,lu⟩ := s.room old.1 bound r l
  obtain ⟨v,uv⟩ := s.later u
  obtain ⟨t,vt⟩ := s.later v
  have ut := (v_ordinal_l (kp_pair_l s.native) t.rank).transitive _ vt _ uv
  let e := s.levelMap hw q t
  let n := s.levelOmega hw q t
  let z := ZFC.models_zf_l (s.level_zfc hw q t)
  obtain ⟨d,Ka,Pa,Ua,rfl,rfl,base,gen⟩ := s.open_prefix hw q t u ut old au
  obtain ⟨β,Kb,Pb,Ub,H',succ,bv,high,sub',gen',same,read',pull⟩ :=
    s.ordinary_step hw q t u ut v vt uv (α:=d) au base gen old.2.1
      (s.raise_table q r u ru rh)
  have bl : D.left.mem (e.map β) s.stages.l :=
    (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).transitive _ v.below _ bv
  have ob := (v_ordinal_l (kp_pair_l s.native) s.stages.top.2.2.1).mem bl
  have ub : D.left.mem u.height (e.map β) := succ.predecessor_mem
  have new := s.close_prefix hw q t bl high gen' sub'
  refine ⟨e.map β,e.map Pb,H',⟨new,v,read'⟩,ob.transitive _ ub _ au,ob.transitive _ ub _ bu,same,?_⟩
  obtainₛ J,sq := ⟪n × n⟫ using (kp_pair_l (ZF.modelsKP z))
  have full := image_product_l (hEN:=s.native.1) (hPN:=KP.exists_pair s.native) e.map e.inj e.full sq
  have eq := product_unique s.native prod full
  subst A
  exact ⟨e.map J,full,pull J x (real_subset k s.native D.groundMap full real)
    (s.raise_table q l u lu lx)⟩

end SmallFactor
#print axioms SmallFactor.capture
end UltimateL.Intro.WeakCollapse.Steel66
