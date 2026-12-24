import UltimateL_WoodinGHSteelWeakUniformPair
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateJoinImage

/-! A formula catalogue is indexed by one genuine small forcing,
one predicate interpretation, and one limit of Woodin cardinals.
The ground and new-real reads are independent fields of the same
complete presentation, so an inductive step cannot change generics. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

structure SteelQueryContext (w L P U : M.Domain) where
  omega : M.IsOmega w
  lim : M.IsLimitOrdinal L
  large : ∀ η, M.mem η L → ∃ δ, M.mem δ L ∧ M.mem η δ ∧ Woodin_d I δ
  strong : M.IsStrongLimitCardinal I L
  wL : M.mem w L
  order : Cond_order_d M P U P
  count : ∃ f : Nat → M.Domain, Function.Surjective f
  W : M.Domain
  τ : M.Domain
  pow : M.IsPowerSetOf W w
  size : M.CardinalLessOrEqual I W τ
  τL : M.mem τ L
  B : M.Domain
  Pwr : M.Domain
  μ : M.Domain
  μL : M.mem μ L
  nm : SteelNameBound C w P μ B Pwr
  Dig : M.Domain
  digits : Npair_d I w Dig

variable {w L P U : M.Domain} (c : SteelQueryContext C w L P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l c.order Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E)
  (ground : ∀ z, Gval_d M P U P G z (e.map z))

def SteelQuery (h : M.Domain → Prop) (H : E.Domain → Prop) : Prop :=
  ∀ η, M.mem η L → ∃ κ X Q F T U₀, M.mem η κ ∧ M.mem κ L ∧
    SteelWeakRows C w κ X Q F T U₀ ∧
    (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ h x)) ∧
    (∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x ↔ H x))

include c in
theorem steel_query_budget (η : M.Domain) (ηL : M.mem η L) :
    ∃ b, M.mem b L ∧ ∀ κ, M.mem κ L → M.mem b κ →
      M.mem η κ ∧ M.mem w κ ∧ M.mem c.τ κ ∧ M.mem c.μ κ := by
  obtain ⟨b,bL,ηb,wb⟩ := steel_budget_join C c.lim.1 ηL c.wL
  obtain ⟨d,dL,bd,τd⟩ := steel_budget_join C c.lim.1 bL c.τL
  obtain ⟨a,aL,da,μa⟩ := steel_budget_join C c.lim.1 dL c.μL
  refine ⟨a,aL,fun κ κL aκ => ?_⟩
  have high {u} (uL : M.mem u L) (uA : M.MemberSubset u a) : M.mem u κ :=
    steel_member_above_subset C c.lim.1 uL aL κL aκ uA
  exact ⟨high ηL (fun t ht => da _ (bd _ (ηb t ht))),high c.wL (fun t ht => da _ (bd _ (wb t ht))),
    high c.τL (fun t ht => da _ (τd t ht)),high c.μL μa⟩

include c g e ground in
theorem steel_query_named_agreement
    {Γ Q F T S Λ Q' F' T' S' : M.Domain}
    (left : SteelNamedPair C w P U Γ Q F T S)
    (right : SteelNamedPair C w P U Λ Q' F' T' S')
    (same : ∀ x, Fn0_d w w x →
      (Tp_projection_d I w w Q F T x ↔ Tp_projection_d I w w Q' F' T' x)) :
    ∀ x, Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x ↔
      Tp_projection_d J (e.map w) (e.map w) (e.map Q') (e.map F') (e.map T') x :=
  rq_projection_equal_image_l Z ZE e.map e.inj e.full c.omega
    (image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) c.omega) (ZFC.dc_l I C c.omega)
    left.pair left.pair right.pair right.pair left.words left.words right.words right.words
    left.pos left.neg right.pos right.neg same left.signed right.signed
    (left.cover.truth_l C c.order g e.map ground) (right.cover.truth_l C c.order g e.map ground)

include c g e ground in
theorem steel_query_of_named_native
    {R A Γ Q F T S : M.Domain} (real : Baire_d I w R) (native : SteelMeasuredBelow (M:=M) w R L A)
    (name : SteelNamedPair C w P U Γ Q F T S)
    (read : ∀ x, Fn0_d w w x → (M.mem x A ↔ Tp_projection_d I w w Q F T x)) :
    SteelQuery C c g e (fun x => M.mem x A)
      (fun x => Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x) := by
  have weak := steel_weak_cofinal_of_native C c.lim c.strong c.wL c.large real native
  intro η ηL
  obtain ⟨b,bL,budget⟩ := steel_query_budget C c η ηL
  obtain ⟨κ,X,Q₀,F₀,T₀,U₀,bκ,kL,src,law⟩ := weak b bL
  obtain ⟨ηκ,wκ,τκ,μκ⟩ := budget κ kL bκ
  obtain ⟨Δ,Q₁,F₁,T₁,S₁,_,new,equiv⟩ := steel_weak_uniform_named_pair C c.omega
    (c.lim.1.mem kL) wκ τκ c.pow c.size src c.count
  have a' := new c.order μκ c.nm
  have equal := steel_query_named_agreement C c g e ground a' name
    (fun x fx => ((equiv Z (FullMap.identity M) x).trans (law x fx)).trans (read x fx))
  exact ⟨κ,X,Q₀,F₀,T₀,U₀,ηκ,kL,src,law,fun x _ => ((equiv ZE e x).symm).trans (equal x)⟩

include c g ground in
theorem steel_query_neg_exists {h : M.Domain → Prop} {H : E.Domain → Prop}
    (src : SteelQuery C c g e h H) :
    SteelQuery C c g e
      (fun x => ¬∃ y r, Fn0_d w w y ∧ Rp_d I c.Dig x y r ∧ h r)
      (fun x => ¬∃ y r, Fn0_d (e.map w) (e.map w) y ∧ Rp_d J (e.map c.Dig) x y r ∧ H r) := by
  have weak : SteelWeakCofinal C w L h := fun b bL => by
    obtain ⟨κ,X,Q,F,T,U₀,bκ,kL,src,law,_⟩ := src b bL
    exact ⟨κ,X,Q,F,T,U₀,bκ,kL,src,law⟩
  have dst := steel_weak_not_exists_cofinal C c.omega c.lim c.large c.strong c.count c.digits weak
  intro η ηL
  obtain ⟨b,bL,budget⟩ := steel_query_budget C c η ηL
  obtain ⟨κ,X,Q,F,T,U₀,bκ,kL,sr,old,new⟩ := src b bL
  obtain ⟨k,X',Q',F',S,U',bk,kL',dr,out⟩ := dst b bL
  obtain ⟨_,wκ,τκ,μκ⟩ := budget κ kL bκ
  obtain ⟨ηk,wk,τk,μk⟩ := budget k kL' bk
  have fwd x fx : Tp_projection_d I w w Q' F' S x ↔
      ¬ ∃ y r, Fn0_d w w y ∧ Rp_d I c.Dig x y r ∧ Tp_projection_d I w w Q F T r :=
    (out x fx).trans (not_congr (exists_congr fun y => exists_congr fun r =>
      and_congr_right fun fy => and_congr_right fun rp => by
        obtain ⟨v,vf,pair⟩ := rp_exists_l I Z c.digits (fn0_function_l K fx) (fn0_function_l K fy)
        have ev := rp_unique_l I Z.1 pair rp
        exact (old r (ev ▸ fn0_of_function_l K vf)).symm))
  obtain ⟨b₀,gb⟩ := g.inhabited
  obtain ⟨j,jck,_,_⟩ := check_map_l c.order Z g gb
  have equal : j = e.map := funext fun a => (gval_check_map_l c.order Z g gb j jck a (e.map a)).mp (ground a)
  subst j
  have tr := steel_weak_neg_exists_generic C c.order g c.omega gb c.digits sr dr e jck
    c.nm.words c.nm.power c.nm.size μκ μk c.pow c.size (c.lim.1.mem kL) wκ τκ (c.lim.1.mem kL') wk τk fwd
  have digits' := YesMetaZFC.SetTheory.Pmax.kq_digits_image_l Z ZE e.map e.inj e.full c.digits
  refine ⟨k,X',Q',F',S,U',ηk,kL',dr,out,fun x fx => (tr x fx).trans (not_congr ?_)⟩
  refine exists_congr fun y => exists_congr fun r => and_congr_right fun fy => and_congr_right fun rp => ?_
  obtain ⟨v,vf,pair⟩ := rp_exists_l J ZE digits' (fn0_function_l (ZF.modelsKP ZE) fx) (fn0_function_l (ZF.modelsKP ZE) fy)
  exact new r ((rp_unique_l J ZE.1 pair rp) ▸ fn0_of_function_l (ZF.modelsKP ZE) vf)

include c g in
theorem steel_query_exists {h : M.Domain → Prop} {H : E.Domain → Prop}
    (src : SteelQuery C c g e h H) :
    SteelQuery C c g e
      (fun x => ∃ y r, Fn0_d w w y ∧ Rp_d I c.Dig x y r ∧ h r)
      (fun x => ∃ y r, Fn0_d (e.map w) (e.map w) y ∧ Rp_d J (e.map c.Dig) x y r ∧ H r) := by
  intro η ηL
  obtain ⟨κ,X,Q,F,T,U₀,ηκ,kL,sr,old,new⟩ := src η ηL
  obtain ⟨C₀,R,Y,m,H₀,S,U',labels,ws,pull,st,sc,pool,ex⟩ := rq_real_projection_l Z C
    c.omega sr.pair c.digits sr.words sr.tree sr.small sr.pool sr.exactness
  have wp := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) c.omega
  have labels' := labels.image_l Z ZE e.map e.inj e.full
  have pull' := image_tree_pullback_l Z ZE e.map e.inj e.full labels.bij.1.1 sr.words pull
  have fs := image_fseq_l Z ZE e.map e.inj e.full c.omega wp sr.words
  have hs := image_fseq_l Z ZE e.map e.inj e.full c.omega wp ws
  have digits' := YesMetaZFC.SetTheory.Pmax.kq_digits_image_l Z ZE e.map e.inj e.full c.digits
  refine ⟨κ,R,Y,H₀,S,U',ηκ,kL,⟨labels.new,ws,st,sc,pool,ex⟩,fun x fx => ?_,fun x fx => ?_⟩
  · apply (labels.projection_l Z c.omega sr.words ws pull fx).trans
    refine exists_congr fun y => exists_congr fun r => and_congr_right fun fy => and_congr_right fun rp => ?_
    obtain ⟨v,vf,pair⟩ := rp_exists_l I Z c.digits (fn0_function_l K fx) (fn0_function_l K fy)
    exact old r ((rp_unique_l I Z.1 pair rp) ▸ fn0_of_function_l K vf)
  · apply (labels'.projection_l ZE wp fs hs pull' fx).trans
    refine exists_congr fun y => exists_congr fun r => and_congr_right fun fy => and_congr_right fun rp => ?_
    obtain ⟨v,vf,pair⟩ := rp_exists_l J ZE digits' (fn0_function_l (ZF.modelsKP ZE) fx)
      (fn0_function_l (ZF.modelsKP ZE) fy)
    exact new r ((rp_unique_l J ZE.1 pair rp) ▸ fn0_of_function_l (ZF.modelsKP ZE) vf)

include c in
theorem steel_query_tower_budget {δ : M.Domain} (dL : M.mem δ L)
    (wd : Woodin_d I δ) :
    ∃ V P₀ U₀ μ B Pwr, V_d I δ V ∧ Ct_carrier_d I w V P₀ ∧
      (∀ a b, Entry_d M a b U₀ ↔ M.mem a P₀ ∧ M.mem b P₀ ∧ Ft_le_d (M:=M) a b) ∧
      M.mem μ L ∧ SteelNameBound C w P₀ μ B Pwr := by
  obtain ⟨w',_,hw',wδ,reg,st,_,_⟩ := wd
  have eq := hw'.eq_l Z.1 c.omega
  subst w'
  obtain ⟨V,rV⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨P₀,U₀,car,ord,_,_⟩ := ct_rank_exists_l C c.omega reg.isLimitOrdinal rV
  obtain ⟨f,fe⟩ := ZFC.inaccessible_enumeration_l I C c.omega wδ reg st rV
  obtainₛ f',fi := ⟪invₛ(f)⟫ via fe
  obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection Z I (fun p pp => ((car p).mp pp).1.1)
  have ps := ZF.exists_compositionInjection Z I ki fi.1
  have sw := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wδ)
  have inf : M.IsInfiniteCardinal I w δ := ⟨reg.isCardinal,sw⟩
  obtainₛ B,wp := ⟪w × P₀⟫ using I
  obtainₛ Pwr,pn := ⟪𝒫(B)⟫
  obtain ⟨μ,mL,ms⟩ := ZF.strong_power_bound_l I Z c.strong dL (ZF.infinite_product_l I Z c.omega inf sw ps wp) pn
  exact ⟨V,P₀,U₀,μ,B,Pwr,rV,car,ord,mL,⟨wp,pn,ms⟩⟩

include c g e ground in
theorem steel_query_reconstitute {η a δ V P₀ U₀ Γ Q F T S : M.Domain}
    (aδ : M.mem a δ) (dL : M.mem δ L) (wd : Woodin_d I δ)
    (hi : ∀ κ, M.mem κ L → M.mem a κ → M.mem η κ ∧ M.mem w κ ∧ M.mem c.τ κ ∧ M.mem c.μ κ)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V P₀)
    (ord : ∀ a b, Entry_d M a b U₀ ↔ M.mem a P₀ ∧ M.mem b P₀ ∧ Ft_le_d (M:=M) a b)
    (ne : ∃ a, M.mem a Γ) (tower : SteelNamedPair C w P₀ U₀ Γ Q F T S)
    (named : SteelNamedPair C w P U Γ Q F T S)
    {h : M.Domain → Prop} {H : E.Domain → Prop}
    (old : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ h x))
    (new : ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x ↔ H x)) :
    ∃ κ X Q' F' A U', M.mem η κ ∧ M.mem κ L ∧ SteelWeakRows C w κ X Q' F' A U' ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q' F' A x ↔ h x)) ∧
      (∀ x, Fn0_d (e.map w) (e.map w) x →
        (Tp_projection_d J (e.map w) (e.map w) (e.map Q') (e.map F') (e.map A) x ↔ H x)) := by
  obtain ⟨κ,Q',F',A,U',aκ,kδ,src,law⟩ := steel_weak_recover_named_pair_at C c.omega wd rank car ord c.count aδ ne tower
  have kL := c.lim.1.transitive δ dL κ kδ
  obtain ⟨ηκ,wκ,τκ,μκ⟩ := hi κ kL aκ
  obtain ⟨_,_,_,_,_,_,newPair,eq⟩ := steel_weak_uniform_named_pair C c.omega (c.lim.1.mem kL)
    wκ τκ c.pow c.size src c.count
  have agree := steel_query_named_agreement C c g e ground (newPair c.order μκ c.nm) named
    (fun x fx => (eq Z (FullMap.identity M) x).trans (law x fx))
  exact ⟨κ,κ,Q',F',A,U',ηκ,kL,src,fun x fx => (law x fx).trans (old x fx),
    fun x fx => ((eq ZE e x).symm.trans (agree x)).trans (new x fx)⟩

include c g ground in
set_option maxHeartbeats 2200000 in
theorem steel_query_not {h : M.Domain → Prop} {H : E.Domain → Prop}
    (src : SteelQuery C c g e h H) :
    SteelQuery C c g e (fun x => ¬h x) (fun x => ¬H x) := by
  intro η ηL
  obtain ⟨a,aL,budget⟩ := steel_query_budget C c η ηL
  obtain ⟨δ,dL,aδ,wd⟩ := c.large a aL
  obtain ⟨V,P₀,U₀,μ,B,Pwr,rank,car,ord,μL,nm⟩ := steel_query_tower_budget C c dL wd
  have O := ct_order_l Z car ord
  obtain ⟨b,bL,ab,μb⟩ := steel_budget_join C c.lim.1 aL μL
  obtain ⟨κ,X,Q,F,T,U',bk,kL,sr,old,new⟩ := src b bL
  have ak := steel_member_above_subset C c.lim.1 aL bL kL bk ab
  have μκ := steel_member_above_subset C c.lim.1 μL bL kL bk μb
  obtain ⟨_,wκ,τκ,mκ⟩ := budget κ kL ak
  obtain ⟨Γ,Y,H₀,T₀,S₀,ne,all,join⟩ := steel_weak_uniform_named_pair C c.omega (c.lim.1.mem kL)
    wκ τκ c.pow c.size sr c.count
  have tower := all O μκ nm
  have own := all c.order mκ c.nm
  apply steel_query_reconstitute C c g e ground aδ dL wd budget rank car ord ne
    (tower.swap C c.count O) (own.swap C c.count c.order)
  · intro x fx
    exact (own.signed x fx).trans (not_congr ((join Z (FullMap.identity M) x).trans (old x fx)))
  · intro x fx
    exact (own.actual_signs C c.omega c.order g e ground x fx).trans
      (not_congr ((join ZE e x).trans (new x fx)))

include c g ground in
set_option maxHeartbeats 2800000 in
theorem steel_query_and {h₀ h₁ : M.Domain → Prop} {H₀ H₁ : E.Domain → Prop}
    (left : SteelQuery C c g e h₀ H₀) (right : SteelQuery C c g e h₁ H₁) :
    SteelQuery C c g e (fun x => h₀ x ∧ h₁ x) (fun x => H₀ x ∧ H₁ x) := by
  intro η ηL
  obtain ⟨a,aL,budget⟩ := steel_query_budget C c η ηL
  obtain ⟨δ,dL,aδ,wd⟩ := c.large a aL
  obtain ⟨V,P₀,U₀,μ,B,Pwr,rank,car,ord,μL,nm⟩ := steel_query_tower_budget C c dL wd
  have O := ct_order_l Z car ord
  obtain ⟨b,bL,ab,μb⟩ := steel_budget_join C c.lim.1 aL μL
  have build {h H} (query : SteelQuery C c g e h H) :
      ∃ Γ Q F T S, SteelNamedPair C w P₀ U₀ Γ Q F T S ∧ SteelNamedPair C w P U Γ Q F T S ∧
        (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ h x)) ∧
        ∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) x ↔ H x) := by
    obtain ⟨κ,X,Q,F,T,U',bk,kL,sr,old,new⟩ := query b bL
    have ak := steel_member_above_subset C c.lim.1 aL bL kL bk ab
    have μκ := steel_member_above_subset C c.lim.1 μL bL kL bk μb
    obtain ⟨_,wκ,τκ,mκ⟩ := budget κ kL ak
    obtain ⟨Γ,Y,F',T',S',_,all,join⟩ := steel_weak_uniform_named_pair C c.omega (c.lim.1.mem kL)
      wκ τκ c.pow c.size sr c.count
    exact ⟨Γ,Y,F',T',S',all O μκ nm,all c.order mκ c.nm,fun x fx =>
      (join Z (FullMap.identity M) x).trans (old x fx),fun x fx =>
      (join ZE e x).trans (new x fx)⟩
  obtain ⟨Γ₀,Q₀,F₀,T₀,S₀,left₀,leftE,old₀,new₀⟩ := build left
  obtain ⟨Γ₁,Q₁,F₁,T₁,S₁,right₀,rightE,old₁,new₁⟩ := build right
  obtain ⟨Γ,Q,F,T,S,tower,read⟩ := steel_named_pair_meet C c.omega O c.count left₀ right₀
  have own : SteelNamedPair C w P U Γ Q F T S := by
    refine ⟨tower.pair,tower.words,tower.pos,tower.neg,tower.signed,?_⟩
    apply steel_cover_from_generics C c.order c.count
    intro G k j jg x fx
    let ZK := preserves_zfc_l c.order C k
    obtain ⟨pp,nn⟩ := read ZK j x
    rcases leftE.cover.truth_l C c.order k j.map jg x fx with p | n
    · rcases rightE.cover.truth_l C c.order k j.map jg x fx with q | nq
      · exact .inl (pp.mpr ⟨p,q⟩)
      · exact .inr (nn.mpr (.inr nq))
    · exact .inr (nn.mpr (.inl n))
  have ne : ∃ z, M.mem z Γ := by
    obtain ⟨z,_,zw⟩ := c.omega.1.1
    obtain ⟨x,xn,_⟩ := ZF.exists_constantFunction Z I (source:=w) zw
    have xE := (fe_fn_image_l Z.1 ZE.1 e.map e.inj e.full _ _ _).mp (fn0_of_function_l K xn)
    have pair := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full own.pair
    have project {T} (tr : Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) T (e.map x)) :
        ∃ z, M.mem z Γ := by
      obtain ⟨f,ff,_,_⟩ := tr
      obtain ⟨q,hq,_⟩ := ff.2.2 (e.map z) (e.mem.mpr zw)
      obtain ⟨a,_,b,bΓ,_⟩ := (pair q).mp hq
      obtain ⟨u,uΓ,_⟩ := (e.full _ _).mp bΓ
      exact ⟨u,uΓ⟩
    exact (own.cover.truth_l C c.order g e.map ground (e.map x) xE).elim project project
  apply steel_query_reconstitute C c g e ground aδ dL wd budget rank car ord ne tower own
  · exact fun x fx => ((read C (FullMap.identity M) x).1).trans (and_congr (old₀ x fx) (old₁ x fx))
  · exact fun x fx => ((read (preserves_zfc_l c.order C g) e x).1).trans (and_congr (new₀ x fx) (new₁ x fx))

#print axioms steel_query_and
#print axioms steel_query_not
#print axioms steel_query_of_named_native
#print axioms steel_query_neg_exists
#print axioms steel_query_exists
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
