import UltimateL_StageForcing

/-! # One chain for the dense sets and real requests -/
namespace UltimateL.Sealing.Levy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable (c : Context.{u}) (w : Window c) (a : CountablePresentation c.C w.order w.generic)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZE" => preserves_zf_l O Z w.generic
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
local_alias "Stage" => InitialGeneric c.C c.w c.δ

def Decided (t : Stage) (D : E.Domain) : Prop :=
  (∃ s p, InitialGeneric.Extends c.C (s := s) (t := t) ∧ Code c w a s p ∧ E.mem p D) ∨
  ∀ u p, InitialGeneric.Extends c.C (s := t) (t := u) → Code c w a u p → ¬ E.mem p D

theorem diagonal_stages_from (s₀ : Stage) (v₀ : Visible c w a s₀) :
    ∃ st : CofinalInitials c.C c.w c.δ,
      (∀ n, InitialGeneric.Extends c.C (s := s₀) (t := st.atStage c.C n)) ∧
      (∀ n, Visible c w a (st.atStage c.C n)) ∧
      (∀ D, ∃ n, Decided c w a (st.atStage c.C n) D) ∧
      (LocalCapture c w a → ∀ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x →
        ∃ n τ, Fn_value_d Z a.e.map (st.carrier n) (st.order n) (st.carrier n)
          c.w τ (st.filter n) x) := by
  classical
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨objs,all⟩ := extension_countable_l (B := w.P) (R := w.U) (z := w.P) (G := w.J) Z enum onto
  let met (t : Stage) (x : E.Domain) := Decided c w a t x ∧
    (LocalCapture c w a → Fn0_d (a.e.map c.w) (a.e.map c.w) x →
      ∃ τ, Fn_value_d Z a.e.map t.carrier t.order t.carrier c.w τ t.filter x)
  have next (s : Stage) (vs : Visible c w a s) (β) (hb : c.M.mem β c.δ) (x : E.Domain) :
      ∃ t, Visible c w a t ∧ c.M.mem β t.height ∧ InitialGeneric.Extends c.C (s := s) (t := t) ∧ met t x := by
    have decide : ∃ b, Visible c w a b ∧ InitialGeneric.Extends c.C (s := s) (t := b) ∧
        ∀ t, InitialGeneric.Extends c.C (s := b) (t := t) → Decided c w a t x := by
      by_cases h : ∃ u p, InitialGeneric.Extends c.C (s := s) (t := u) ∧ Code c w a u p ∧ E.mem p x
      · obtain ⟨u,p,ext,code,hit⟩ := h
        exact ⟨u,code.visible c w a,ext,fun _ e => .inl ⟨u,p,e,code,hit⟩⟩
      · exact ⟨s,vs,⟨fun _ g => g,fun _ _ => Iff.rfl⟩,fun _ e => .inr
          fun u p f code hit => h ⟨u,p,InitialGeneric.Extends.trans c.C e f,code,hit⟩⟩
    obtain ⟨b,vb,sb,done⟩ := decide
    obtain ⟨d,vd,high,bd⟩ := vb.higher c w a β hb
    by_cases want : LocalCapture c w a ∧ Fn0_d (a.e.map c.w) (a.e.map c.w) x
    · obtain ⟨t,vt,dt,hit⟩ := want.1 d vd x want.2
      have bt := InitialGeneric.Extends.trans c.C bd dt
      exact ⟨t,vt,dt.1 _ high,InitialGeneric.Extends.trans c.C sb bt,done t bt,
        fun _ fx => (vt.contains_iff_named c w a fx).mp hit⟩
    · exact ⟨d,vd,high,InitialGeneric.Extends.trans c.C sb bd,done d bd,
        fun cap fx => (want ⟨cap,fx⟩).elim⟩
  let ready (s : Stage) := Visible c w a s ∧ InitialGeneric.Extends c.C (s := s₀) (t := s)
  obtain ⟨st,valid,metAll⟩ := CofinalInitials.of_requests c.C c.count objs ready met s₀
    ⟨v₀,fun _ h => h,fun _ _ => Iff.rfl⟩ (by
      intro s vs β hb x
      obtain ⟨t,vt,high,st,ok⟩ := next s vs.1 β hb x
      exact ⟨t,⟨vt,InitialGeneric.Extends.trans c.C vs.2 st⟩,high,st,ok⟩)
  refine ⟨st,fun n => (valid n).2,fun n => (valid n).1,?_,?_⟩
  · intro D
    obtain ⟨n,rfl⟩ := all D
    exact ⟨n+1,(metAll n).1⟩
  · intro cap x fx
    obtain ⟨n,rfl⟩ := all x
    exact ⟨n+1,(metAll n).2 cap fx⟩

theorem diagonal_stages :
    ∃ st : CofinalInitials c.C c.w c.δ,
      (∀ n, Visible c w a (st.atStage c.C n)) ∧
      (∀ D, ∃ n, Decided c w a (st.atStage c.C n) D) ∧
      (LocalCapture c w a → ∀ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x →
        ∃ n τ, Fn_value_d Z a.e.map (st.carrier n) (st.order n) (st.carrier n)
          c.w τ (st.filter n) x) := by
  obtain ⟨s,v⟩ := visible_start c w a
  obtain ⟨st,_,ok⟩ := diagonal_stages_from c w a s v
  exact ⟨st,ok⟩

variable (st : CofinalInitials c.C c.w c.δ)
    (valid : ∀ n, Visible c w a (st.atStage c.C n))
    (meet : ∀ D, ∃ n, Decided c w a (st.atStage c.C n) D)

def Selected (p : E.Domain) : Prop :=
  ∃ n s, Code c w a s p ∧ InitialGeneric.Extends c.C (s := s) (t := st.atStage c.C n)

include valid in
theorem Selected.union (q : c.M.Domain) :
    (∃ n, st.filter n q) ↔ ∃ p t H, Selected c w a st p ∧ KPair_d E p t H ∧ E.mem (a.e.map q) H := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨p,code⟩ := (valid n).code c w a
    obtain ⟨t,H,ph,_,_⟩ := id code
    exact ⟨p,t,H,⟨n,_,code,⟨fun _ h => h,fun _ _ => Iff.rfl⟩⟩,ph,(code.read c w a ph q).mpr hn⟩
  · rintro ⟨p,t,H,⟨n,s,code,ext⟩,ph,hq⟩
    have g := (code.read c w a ph q).mp hq
    exact ⟨n,(ext.2 q (s.generic.proper _ g).1).mp g⟩

include valid meet in
theorem selected_generic :
    ∃ T U : E.Domain, Cond_order_d E T U T ∧ Generic_d E T U T (Selected c w a st) := by
  obtain ⟨T,U,order,carrier,edge⟩ := stage_forcing c w a
  have proper (p) (hp : Selected c w a st p) : E.mem p T ∧ p ≠ T := by
    obtain ⟨_,s,code,_⟩ := hp
    have pt := (carrier p).mpr ⟨s,code⟩
    exact ⟨pt,fun eq => KP.mem_irrefl_d (ZF.modelsKP ZE) T (eq ▸ pt)⟩
  have mono {i j : Nat} (ij : i ≤ j) :
      InitialGeneric.Extends c.C (s := st.atStage c.C i) (t := st.atStage c.C j) :=
    ⟨st.monotone i j ij,st.agrees i j ij⟩
  have lower (p q) (hp : Selected c w a st p) (hq : Selected c w a st q) :
      ∃ r, Selected c w a st r ∧ Entry_d E r p U ∧ Entry_d E r q U := by
    obtain ⟨i,s,hs,si⟩ := id hp
    obtain ⟨j,t,ht,tj⟩ := id hq
    obtain ⟨r,hr⟩ := (valid (max i j)).code c w a
    have rt := (carrier r).mpr ⟨_,hr⟩
    exact ⟨r,⟨max i j,_,hr,⟨fun _ h => h,fun _ _ => Iff.rfl⟩⟩,
      (edge r p).mpr ⟨rt,(proper _ hp).1,(hr.prolong c w a hs).mpr
        (InitialGeneric.Extends.trans c.C si (mono (Nat.le_max_left i j)))⟩,
      (edge r q).mpr ⟨rt,(proper _ hq).1,(hr.prolong c w a ht).mpr
        (InitialGeneric.Extends.trans c.C tj (mono (Nat.le_max_right i j)))⟩⟩
  refine ⟨T,U,order,proper,?_,?_,lower,?_⟩
  · obtain ⟨p,hp⟩ := (valid 0).code c w a
    exact ⟨p,0,_,hp,⟨fun _ h => h,fun _ _ => Iff.rfl⟩⟩
  · rintro p q ⟨n,s,hs,ext⟩ hq pq
    obtain ⟨t,ht⟩ := (carrier _).mp hq
    exact ⟨n,t,ht,InitialGeneric.Extends.trans c.C
      ((hs.prolong c w a ht).mp ((edge p q).mp pq).2.2) ext⟩
  · intro p hp D dense
    obtain ⟨n,h⟩ := meet D
    rcases h with ⟨s,q,sn,code,hit⟩ | no
    · exact ⟨q,⟨n,s,code,sn⟩,hit⟩
    obtain ⟨q,hq⟩ := (valid n).code c w a
    have sel : Selected c w a st q := ⟨n,_,hq,⟨fun _ h => h,fun _ _ => Iff.rfl⟩⟩
    obtain ⟨r,hr,rp,rq⟩ := lower p q hp sel
    obtain ⟨x,hx,hit⟩ := dense r ⟨(proper _ hr).1,(proper _ hr).2,rp⟩
    obtain ⟨u,hu⟩ := (carrier _).mp hx.1
    have xq := order.trans x r q hx.1 (proper _ hr).1 (proper _ sel).1 hx.2.2 rq
    exact (no u x ((hu.prolong c w a hq).mp ((edge x q).mp xq).2.2) hu hit).elim


/-- A single genuine collapse and aligned common model, without external
well-foundedness. The implication at the end records the real requests
on this very same chain. The earlier conclusions are unconditional. -/
theorem aligned_visible_collapse_from (s₀ : Stage) (v₀ : Visible c w a s₀)
    {K₀ P₀ R₀ : c.M.Domain} (l : Levy Z c.w c.δ K₀ P₀ R₀) :
    ∃ H, ∃ g : Generic_d c.M P₀ R₀ P₀ H, (∀ p, c.M.mem p s₀.carrier → (s₀.filter p ↔ H p)) ∧
      (∀ p, H p → ∃ t, Visible c w a t ∧ InitialGeneric.Extends c.C (s := s₀) (t := t) ∧
        t.filter p) ∧
      let h : Collapse c := ⟨K₀,P₀,R₀,l,H,g⟩
      ∃ k : FullMap c.M (Collapse.extension c h),
      (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧ Keeps c.C c.δ h.H a.e ∧
      ∃ D : Structure.{u}, D.Models ZF ∧
        ∃ (e : FullMap E D) (f : FullMap (Collapse.extension c h) D),
          (∀ x, e.map (a.e.map x) = f.map (k.map x)) ∧
          (LocalCapture c w a → ∀ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x →
            ∃ y, Fn0_d (k.map c.w) (k.map c.w) y ∧ Fn_read_d a.e.map k.map y x) := by
  obtain ⟨st,above,vis,meet,reads⟩ := diagonal_stages_from c w a s₀ v₀
  obtain ⟨T,U,ord,gen⟩ := selected_generic c w a st vis meet
  let H (p : c.M.Domain) := ∃ n, st.filter n p
  have g := st.realize c.C l c.omega c.woodin w.rank
  let h : Collapse c := ⟨K₀,P₀,R₀,l,H,g⟩
  let o := Levy.poset Z l
  have od := v_ordinal_l I w.rank
  have kept := st.keeps c.C l od a.e (fun n => (vis n).seen c w a)
  obtain ⟨e,eg⟩ := check_map ZE ord gen
  obtain ⟨k,ck,f,align⟩ := stage_union_common_ambient Z O o w.generic g a.e a.ground ord gen e eg
    (Selected.union c w a st vis)
  refine ⟨H,g,fun p hp => ⟨fun h => ⟨0,((above 0).2 p hp).mp h⟩,
    fun ⟨i,hi⟩ => ((above i).2 p hp).mpr hi⟩,
    fun p ⟨i,hi⟩ => ⟨_,vis i,above i,hi⟩,
    k,ck,kept,_,preserves_zf_l ord ZE gen,e,f,fun x => (align x).symm,?_⟩
  intro cap x fx
  obtain ⟨n,τ,named⟩ := reads cap x fx
  let s := st.atStage c.C n
  obtain ⟨j,y,_,cj,fy,read⟩ := initial_name_persists c.C s l c.omega
    (od.transitive _ s.below) g (fun p hp => (st.restriction c.C n hp).symm) named
  have eq : j = k.map := funext fun z => (cj z).unique_l o Z g (ck z)
  subst j
  exact ⟨y,fy,read⟩

theorem aligned_visible_collapse :
    ∃ (h : Collapse c) (k : FullMap c.M (Collapse.extension c h)),
      (∀ x, Gval_d c.M h.P h.U h.P h.H x (k.map x)) ∧ Keeps c.C c.δ h.H a.e ∧
      ∃ D : Structure.{u}, D.Models ZF ∧
        ∃ (e : FullMap E D) (f : FullMap (Collapse.extension c h) D),
          (∀ x, e.map (a.e.map x) = f.map (k.map x)) ∧
          (LocalCapture c w a → ∀ x, Fn0_d (a.e.map c.w) (a.e.map c.w) x →
            ∃ y, Fn0_d (k.map c.w) (k.map c.w) y ∧ Fn_read_d a.e.map k.map y x) := by
  obtain ⟨s,v⟩ := visible_start c w a
  obtain ⟨K,P,R,l⟩ := levy_exists Z c.w c.δ
  obtain ⟨H,g,_,_,out⟩ := aligned_visible_collapse_from c w a s v l
  exact ⟨⟨K,P,R,l,H,g⟩,out⟩

theorem LocalCapture.alignedCuts (capture : LocalCapture c w a) : AlignedCuts c w := by
  obtain ⟨h,k,ck,right,D,ZD,e,f,align,read⟩ := aligned_visible_collapse c w a
  let ZB := Collapse.zf c h
  let ord := Levy.poset Z h.levy
  have bd := bounded_hits c.C c.omega h.levy c.woodin w.rank h.generic
  obtain ⟨R,r⟩ := baire_exists_l I Z c.omega
  have real := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a r
  have hw := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZB) c.omega
  obtain ⟨S,hs⟩ := baire_exists_l (kp_pair_l (ZF.modelsKP ZB)) ZB hw
  have rA := (Measure.copy_omega c.C w.order w.generic c.omega c.woodin w.rank w.carrier a).1 ▸ real
  have eq := baire_eq_of_mutual_reads ZE ZB ZD a.e k e f rA hs align (read capture)
    (fun _ fy => BoundedHits.transfer_by_graph c.C ord h.generic k ck bd ZE a.e right fy)
  have left := (shared_cuts_at_of_real_agreement c w h a k ck ZD e f real hs eq align).1
  exact ⟨h,a.e,k,a.ground,ck,left,right,D,ZD,e,f,fun x _ => align x⟩

end UltimateL.Sealing.Levy
