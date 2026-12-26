import UltimateL_WoodinGHSteelQueryCatalogue
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSlot
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateBoundedTree
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackImage
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackMeasures

/-! Exact bounded and oracle atoms for Steel's fixed-forcing catalogue. The
same finite raw pack is used in the ground, the checked forcing extension,
and each auxiliary tower used to construct cofinally complete rows. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w L P U : M.Domain} (c : SteelQueryContext C w L P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l c.order Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E)
  (ground : ∀ z, Gval_d M P U P G z (e.map z))

omit C in
theorem steel_raw_unique (Z₀ : M.Models ZF) {w N : M.Domain}
    (digits : Npair_d (kp_pair_l (ZF.modelsKP Z₀)) w N)
    {n} {a b : Fin n → M.Domain} {r : M.Domain}
    (ra : Kq_raw_d (kp_pair_l (ZF.modelsKP Z₀)) w N a r)
    (rb : Kq_raw_d (kp_pair_l (ZF.modelsKP Z₀)) w N b r) : a = b := by
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  let K₀ := ZF.modelsKP Z₀
  induction n generalizing r with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨_,a0,x,ax,pr⟩ := ra
    obtain ⟨_,b0,y,by₁,qr⟩ := rb
    obtain ⟨rfl,e0⟩ := rp_injective_l I₀ Z₀.1 digits
      (fn0_function_l K₀ ax.real_l.1) (fn0_function_l K₀ a0)
      (fn0_function_l K₀ by₁.real_l.1) (fn0_function_l K₀ b0) pr qr
    have same := ih ax by₁
    exact funext (Fin.cases e0 (fun j => congrFun same j))

omit C in
theorem steel_raw_image (ZM : M.Models ZF) {N : Structure.{u}} (ZN : N.Models ZF) (m : FullMap M N)
    {w D : M.Domain} (digits : Npair_d (kp_pair_l (ZF.modelsKP ZM)) w D) {n} {v : Fin n → M.Domain} {r : M.Domain}
    (h : Kq_raw_d (kp_pair_l (ZF.modelsKP ZM)) w D v r) :
    Kq_raw_d (kp_pair_l (ZF.modelsKP ZN)) (m.map w) (m.map D) (m.map ∘ v) (m.map r) := by
  let Z₀ := ZM
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  let J₀ := kp_pair_l (ZF.modelsKP ZN)
  have fn {a : M.Domain} (f : Fn0_d w w a) : Fn0_d (m.map w) (m.map w) (m.map a) :=
    (rq_fn_image_l Z₀ ZN m.map m.inj m.full w w a).mp f
  induction n generalizing r with
  | zero => exact fn h
  | succ n ih =>
    obtain ⟨fr,fa,x,h,rel⟩ := h
    refine ⟨fn fr,fn fa,m.map x,ih h,?_⟩
    have fr' := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN))
      m.map m.inj m.full (fn0_function_l (ZF.modelsKP ZM) fr)
    have xf := fn0_function_l (ZF.modelsKP ZM) h.real_l.1
    have yf := fn0_function_l (ZF.modelsKP ZM) fa
    have entry := image_entry_iff_l m.map m.inj m.full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1
    refine ⟨fr'.1.1,fun i q => ⟨?_,?_⟩⟩
    · intro iq
      obtain ⟨i₀,q₀,iq₀,rfl,rfl⟩ := (image_entries_l m.map m.full rel.1 i q).mp iq
      obtain ⟨a,b,ia,ib,p,code,pq⟩ := (rel.2 i₀ q₀).mp iq₀
      exact ⟨m.map a,m.map b,(entry _ _ _).mp ia,(entry _ _ _).mp ib,
        m.map p,image_kpair_l m.map m.full code,(entry _ _ _).mp pq⟩
    · rintro ⟨a,b,ia,ib,p,code,pq⟩
      obtain ⟨i₀,a₀,ia₀,rfl,rfl⟩ := (image_entries_l m.map m.full xf.1.1 i a).mp ia
      obtain ⟨i₁,b₀,ib₀,eq,rfl⟩ := (image_entries_l m.map m.full yf.1.1 (m.map i₀) b).mp ib
      have ei₀ := m.inj eq
      subst i₁
      obtain ⟨p₀,cp₀⟩ := I₀.total a₀ b₀
      have ep : m.map p₀ = p := J₀.unique (image_kpair_l m.map m.full cp₀) code
      subst p
      have np : Np_d J₀ (m.map D) (m.map a₀) (m.map b₀) q :=
        ⟨m.map p₀,code,pq⟩
      have qw := (np_type_l J₀ (kq_digits_image_l ZM ZN m.map m.inj m.full digits) np).2.2
      obtain ⟨q₀,_,rfl⟩ := (m.full w q).mp qw
      have pp₀ := (entry p₀ q₀ D).mpr pq
      exact (entry _ _ _).mp ((rel.2 i₀ q₀).mpr ⟨a₀,b₀,ia₀,ib₀,p₀,cp₀,pp₀⟩)

include c g in
theorem SteelQuery.congr {h h' : M.Domain → Prop} {H H' : E.Domain → Prop}
    (s : SteelQuery C c g e h H)
    (a : ∀ r, Fn0_d w w r → (h r ↔ h' r))
    (b : ∀ r, Fn0_d (e.map w) (e.map w) r → (H r ↔ H' r)) :
    SteelQuery C c g e h' H' := by
  intro η ηL
  obtain ⟨κ,X,Q,F,T,U₀,ηκ,kL,rows,old,new⟩ := s η ηL
  exact ⟨κ,X,Q,F,T,U₀,ηκ,kL,rows,
    fun x fx => (old x fx).trans (a x fx),fun x fx => (new x fx).trans (b x fx)⟩

include c g e ground in
theorem steel_query_bounded {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (bounded : φ.IsDelta0) :
    SteelQuery C c g e
      (fun r => ∃ v, Kq_raw_d I w c.Dig v r ∧ Formula.satisfies ⟨v,fun _ => w⟩ φ)
      (fun r => ∃ v, Kq_raw_d J (e.map w) (e.map c.Dig) v r ∧
        Formula.satisfies ⟨v,fun _ => e.map w⟩ φ) := by
  obtain ⟨C₀,words⟩ := ZF.fseq_space_exists_l I Z c.omega w
  obtain ⟨Q,F,T,pair,fs,tr,pos⟩ := kq_bounded_tree_l C c.omega c.digits words φ closed bounded
  obtain ⟨Q',F',S,pair',fs',sr,neg⟩ :=
    kq_bounded_tree_l C c.omega c.digits words (.neg φ) closed (.neg bounded)
  have qq := Z.1.eq_of_same_members Q' Q fun x => (pair' x).trans (pair x).symm
  subst Q'
  have ff := Z.1.eq_of_same_members F' F fun x => (fs' x).trans (fs x).symm
  subst F'
  have law (N : Structure.{u}) (ZN : N.Models ZF) (m : FullMap M N) (om : N.IsOmega (m.map w))
      (v : Fin n → N.Domain) (r : N.Domain)
      (pack : Kq_raw_d (kp_pair_l (ZF.modelsKP ZN)) (m.map w) (m.map c.Dig) v r) :=
    And.intro (pos N ZN m.map m.inj m.full om v r pack (m.map w))
      ((neg N ZN m.map m.inj m.full om v r pack (m.map w)).trans (Formula.satisfies_neg_iff ..))
  have named {P₀ U₀} (O : Cond_order_d M P₀ U₀ P₀) : SteelNamedPair C w P₀ U₀ w Q F T S := by
    refine ⟨pair,fs,tr,sr,?_,?_⟩
    · intro r fr
      obtain ⟨v,vr⟩ := kq_raw_decode_l Z c.digits fr n
      exact ((law M Z (FullMap.identity M) c.omega v r vr).2).trans
        (not_congr (law M Z (FullMap.identity M) c.omega v r vr).1.symm)
    apply steel_cover_from_generics C O c.count
    intro G₀ g₀ m _ r fr
    let Z₀ := preserves_zf_l O Z g₀
    have om := image_omega_kp_l m.map m.inj m.full Z (ZF.modelsKP Z₀) c.omega
    obtain ⟨v,vr⟩ := kq_raw_decode_l Z₀ (kq_digits_image_l Z Z₀ m.map m.inj m.full c.digits) fr n
    rcases Classical.em (Formula.satisfies ⟨v,fun _ => m.map w⟩ φ) with h | h
    · exact .inl ((law _ Z₀ m om v r vr).1.mpr h)
    · exact .inr ((law _ Z₀ m om v r vr).2.mpr h)
  intro η ηL
  obtain ⟨a,aL,hi⟩ := steel_query_budget C c η ηL
  obtain ⟨δ,dL,aδ,wd⟩ := c.large a aL
  obtain ⟨V,P₀,U₀,μ,B,Pwr,rank,car,ord,_,_⟩ := steel_query_tower_budget C c dL wd
  have O := ct_order_l Z car ord
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) c.omega
  obtain ⟨z,_,zw⟩ := c.omega.1.1
  refine steel_query_reconstitute C c g e ground aδ dL wd hi rank car ord ⟨z,zw⟩
    (named O) (named c.order) (fun r fr => ?_) (fun r fr => ?_)
  · constructor
    · intro h
      obtain ⟨v,vr⟩ := kq_raw_decode_l Z c.digits fr n
      exact ⟨v,vr,(law M Z (FullMap.identity M) c.omega v r vr).1.mp h⟩
    · rintro ⟨v,vr,h⟩
      exact (law M Z (FullMap.identity M) c.omega v r vr).1.mpr h
  · constructor
    · intro h
      obtain ⟨v,vr⟩ := kq_raw_decode_l ZE (kq_digits_image_l Z ZE e.map e.inj e.full c.digits) fr n
      exact ⟨v,vr,(law _ ZE e om v r vr).1.mp h⟩
    · rintro ⟨v,vr,h⟩
      exact (law _ ZE e om v r vr).1.mpr h

include c g in
theorem steel_query_slot {h : M.Domain → Prop} {H : E.Domain → Prop}
    (s : SteelQuery C c g e h H) {n} (j : Fin n) :
    SteelQuery C c g e
      (fun r => ∃ v, Kq_raw_d I w c.Dig v r ∧ h (v j))
      (fun r => ∃ v, Kq_raw_d J (e.map w) (e.map c.Dig) v r ∧ H (v j)) := by
  obtain ⟨f,fn,slot⟩ := kq_slot_l Z c.digits j
  obtain ⟨K₀,words⟩ := ZF.fseq_space_exists_l I Z c.omega w
  obtain ⟨q,pref,ev⟩ := kq_letter_prefix_l Z words fn
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) c.omega
  have words' := image_fseq_l Z ZE e.map e.inj e.full c.omega om words
  have pref' := pf_map_image_l Z ZE e.map e.inj e.full pref
  intro η ηL
  obtain ⟨κ,X,Q,F,T,U₀,ηκ,kL,src,old,new⟩ := s η ηL
  obtain ⟨T',tr,pull⟩ := tp_prefix_pull_l Z (P := X) pref words src.words src.tree
  have upper := pull.image_l Z ZE e.map e.inj e.full c.omega om pref src.words
  have fs := image_fseq_l Z ZE e.map e.inj e.full c.omega om src.words
  have pair := image_product_l (hEM := Z.1) (hPM := KP.exists_pair K) (hEN := ZE.1)
    (hPN := KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full src.pair
  have lo r (fr : Fn0_d w w r) v (vr : Kq_raw_d I w c.Dig v r) :=
    (pull.projection_l Z pref c.omega words src.words src.pair fr (vr.real_l.2 j)
      (ev M Z id (fun _ _ h => h) (FullMap.identity M).full _ _
        (slot M Z id (fun _ _ h => h) (FullMap.identity M).full v r vr))).trans
      (old (v j) (vr.real_l.2 j))
  have up r (fr : Fn0_d (e.map w) (e.map w) r)
      v (vr : Kq_raw_d J (e.map w) (e.map c.Dig) v r) :=
    (upper.projection_l ZE pref' om words' fs pair fr (vr.real_l.2 j)
      (ev E ZE e.map e.inj e.full _ _ (slot E ZE e.map e.inj e.full v r vr))).trans
      (new (v j) (vr.real_l.2 j))
  refine ⟨κ,X,Q,F,T',U₀,ηκ,kL,
    ⟨src.pair,src.words,tr,src.small,src.pool,fun r fr => ?_⟩,fun r fr => ?_,fun r fr => ?_⟩
  · obtain ⟨v,vr⟩ := kq_raw_decode_l Z c.digits fr n
    have fv := vr.real_l.2 j
    have read := ev M Z id (fun _ _ h => h) (FullMap.identity M).full _ _
      (slot M Z id (fun _ _ h => h) (FullMap.identity M).full v r vr)
    exact (pull.projection_l Z pref c.omega words src.words src.pair fr fv read).trans
      ((src.exactness _ fv).trans (pull.measured_l Z pref c.omega words src.words src.pair fr fv read).symm)
  · constructor
    · intro h₀
      obtain ⟨v,vr⟩ := kq_raw_decode_l Z c.digits fr n
      exact ⟨v,vr,(lo r fr v vr).mp h₀⟩
    · rintro ⟨v,vr,h₀⟩
      exact (lo r fr v vr).mpr h₀
  · constructor
    · intro h₀
      obtain ⟨v,vr⟩ := kq_raw_decode_l ZE (kq_digits_image_l Z ZE e.map e.inj e.full c.digits) fr n
      exact ⟨v,vr,(up r fr v vr).mp h₀⟩
    · rintro ⟨v,vr,h₀⟩
      exact (up r fr v vr).mpr h₀

#print axioms steel_raw_unique
#print axioms steel_raw_image
#print axioms steel_query_bounded
#print axioms steel_query_slot
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
