import UltimateL_WoodinProductLevyRStar

/-!
# One coordinate identity suffices: no family of dense maps is an input

The check on the concrete global product → Lévy graph F is that
for each n there is α < δ such that F(p↾n) is exactly F(p) on the
coordinates below α. We derive every prefix graph, its density, and
the preceding generic-extension comparison from this condition.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}}

/-- Ground graph condition, using only single cells of finite functions.
The cut α may depend on n, not on the condition or on the generic. -/
def ReadsCut (Z : M.Models ZF) (w A F n α : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP Z)
  ∀ m, M.mem m w → ∀ p, Fp_at_d I w A m p →
    ∀ s, Fp_at_d I w A n s → M.IsRestrictionOf I s p n →
    ∀ y z, Entry_d M p y F → Entry_d M s z F →
    ∀ γ k x a, KPair_d M x γ k → (Entry_d M x a z ↔ M.mem γ α ∧ Entry_d M x a y)

def ReadsCuts (Z : M.Models ZF) (w A δ F : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∃ α, M.mem α δ ∧ ReadsCut Z w A F n α

variable (cm : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l cm
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A U P R Q S F C T K n α K₀ D V : M.Domain} {G : M.Domain → Prop}

include cm in
private theorem proper {a b : M.Domain} (h : M.mem a b) : a ≠ b :=
  fun e => KP.mem_irrefl_d (ZF.modelsKP Z) b (e ▸ h)

/-- Images of all length-n product conditions belong to the genuine
ordinary collapse below α, including the finite graph bound. -/
private theorem image_bounded (hi : Levy Z w δ K Q S)
    (lo : Levy Z w α K₀ D V) (oa : M.IsOrdinal α) (hn : M.mem n w)
    (cut : ReadsCut Z w A F n α)
    (dense : Dmap_d P R P Q S Q F)
    {s z : M.Domain} (fs : Fp_at_d I w A n s) (sz : Entry_d M s z F) :
    M.mem z D := by
  have self : M.IsRestrictionOf I s s n :=
    ⟨fs.function.1,fun i t => ⟨fun it => ⟨(fs.domain i).mpr ⟨t,it⟩,it⟩,And.right⟩⟩
  obtain ⟨fz,val⟩ := (hi.conditions z).mp (dense.domain s z sz).2.1
  have restricted : LevyValues w α z := by
    intro x a e
    obtain ⟨γ,_,k,kw,code,ag⟩ := val x a e
    exact ⟨γ,((cut n hn s fs s fs self z z sz sz γ k x a code).mp e).1,k,kw,code,ag⟩
  refine (lo.conditions z).mpr ⟨⟨⟨fz.1.1,?_⟩,fz.2⟩,restricted⟩
  rintro x a ⟨v,cv,hv⟩
  obtain ⟨γ,ga,k,kw,code,ag⟩ := restricted x a ⟨v,(prep_kpair_iff_l Z.1 I _ _ _).mp cv,hv⟩
  exact ⟨(lo.positions x).mpr ⟨γ,ga,k,kw,(prep_kpair_iff_l Z.1 I _ _ _).mpr code⟩,
    oa.transitive γ ga a ag⟩

/-- For each condition in the shorter collapse, a refinement comes
from a source of exactly length n. Restrict a long source and pad a
short one. This is where the one-cell identity is used for density. -/
private theorem dense_at_cut (hw : M.IsOmega w)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (lo : Levy Z w α K₀ D V)
    (oa : M.IsOrdinal α) (ad : M.MemberSubset α δ)
    (dense : Dmap_d P R P Q S Q F) (hn : M.mem n w) (cut : ReadsCut Z w A F n α)
    {q} (qd : M.mem q D) :
    ∃ s z, Fp_at_d I w A n s ∧ Entry_d M s z F ∧ Entry_d M z q V := by
  obtain ⟨_,emb,id⟩ := initial_embedding cm lo hi oa ad hw
  have qQ := (emb.domain _ _ ((id q q).mpr ⟨qd,rfl⟩)).2.2.1
  obtain ⟨p,y,py,yq⟩ := dense.dense q qQ (proper cm qQ)
  have pP := (dense.domain p y py).1.1
  obtain ⟨m,hm,fp⟩ := (prod.conditions p).mp pP
  have get (s : M.Domain) (fs : Fp_at_d I w A n s) : ∃ z, Entry_d M s z F := by
    have sp := (prod.conditions s).mpr ⟨n,hn,fs⟩
    exact dense.total s sp (proper cm sp)
  have done {s z} (fs : Fp_at_d I w A n s) (sz : Entry_d M s z F)
      (le : M.MemberSubset q z) : Entry_d M z q V :=
    (lo.order z q).mpr ⟨image_bounded cm hi lo oa hn cut dense fs sz,qd,le⟩
  have long (nm : M.MemberSubset n m) :
      ∃ s z, Fp_at_d I w A n s ∧ Entry_d M s z F ∧ Entry_d M z q V := by
    obtain ⟨s,sp,fs⟩ := fp.restrict_l Z nm
    obtain ⟨z,sz⟩ := get s fs
    refine ⟨s,z,fs,sz,done fs sz ?_⟩
    intro v vq
    obtain ⟨x,a,c⟩ := ((lo.conditions q).mp qd).1.1.1.1 v vq
    have kv := (prep_kpair_iff_l Z.1 I _ _ _).mp c
    obtain ⟨γ,ga,k,_,cx,_⟩ := ((lo.conditions q).mp qd).2 x a ⟨v,kv,vq⟩
    have e : Entry_d M x a y := ⟨v,kv,((hi.order y q).mp yq).2.2 v vq⟩
    obtain ⟨b,cb,bz⟩ := (cut m hm p fp s fs sp y z py sz γ k x a cx).mpr ⟨ga,e⟩
    exact kpair_unique_l M Z.1 cb kv ▸ bz
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hn hm with eq | lt | gt
  · exact long (fun _ hi' => eq ▸ hi')
  · exact long ((hw.members_areOrdinals (ZF.modelsKP Z) m hm).transitive.memberSubset lt)
  · have mn := (hw.members_areOrdinals (ZF.modelsKP Z) n hn).transitive.memberSubset gt
    obtain ⟨s,fs,_,le⟩ := fp.pad_l Z hw hn fa mn
    obtain ⟨z,sz⟩ := get s fs
    have sp := (prod.order s p).mpr ⟨(prod.conditions s).mpr ⟨n,hn,fs⟩,pP,le⟩
    have zy := ((hi.order z y).mp (dense.mono s p z y sz py sp)).2.2
    exact ⟨s,z,fs,sz,done fs sz (fun v vq => zy v (((hi.order y q).mp yq).2.2 v vq))⟩


include cm in
/-- The restricted relation is constructed by separation inside the
ground, retaining precisely the old entries with source in C. -/
private theorem restricted_graph (F C : M.Domain) :
    ∃ B, ∀ p q, Entry_d M p q B ↔ M.mem p C ∧ Entry_d M p q F := by
  have zf := Z
  obtainₛ B,rel := ⟪a ∈ F | ∃ p ∈ C, ∃ q, kpair_sat_l(a,p,q)⟫
  refine ⟨B,?_⟩
  intro p q
  constructor
  · rintro ⟨a,ca,ab⟩
    obtain ⟨af,s,sc,t,ca'⟩ := (rel a).mp ab
    exact ⟨(kpair_injective_l M ca' ca).1 ▸ sc,a,ca,af⟩
  · rintro ⟨pc,a,ca,af⟩
    exact ⟨a,ca,(rel a).mpr ⟨af,p,pc,q,ca⟩⟩

/-- Retaining the chosen cut height matters at the empty prefix: the
collapses of heights zero and one there cannot be distinguished by
their condition sets. No uniqueness inference from density is used. -/
theorem slice_at_cut (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (hn : M.mem n w) (pre : Fp_prefix_d Z w A n C T) (ad : M.mem α δ)
    (cut : ReadsCut Z w A F n α) : ∃ s : Slice Z w δ F C T, s.α = α := by
  have oa := od.mem ad
  have le := od.transitive.memberSubset ad
  obtain ⟨K₀,D,V,lo⟩ := levy_exists Z w α
  obtain ⟨B,graph⟩ := restricted_graph cm F C
  have sub := pre.product_read_l Z prod hn
  have target {p x} (px : Entry_d M p x B) : M.mem x D :=
    image_bounded cm hi lo oa hn cut dense
      ((pre.conditions p).mp ((graph p x).mp px).1) ((graph p x).mp px).2
  obtain ⟨_,left,il⟩ := pre.regular_l Z prod hn
  obtain ⟨_,right,ir⟩ := initial_embedding cm lo hi oa le hw
  refine ⟨⟨α,ad,K₀,D,V,B,?_,?_,graph⟩,rfl⟩
  · exact lo
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p pc _
    have pp := ((sub.1 p).mp pc).1
    obtain ⟨x,px⟩ := dense.total p pp (proper cm pp)
    exact ⟨x,(graph p x).mpr ⟨pc,px⟩⟩
  · intro p x px
    have pc := ((graph p x).mp px).1
    exact ⟨⟨pc,proper cm pc⟩,target px,proper cm (target px)⟩
  · intro p x y px py
    exact dense.functional p x y ((graph p x).mp px).2 ((graph p y).mp py).2
  · intro p q x y px qy pq
    apply (right.order x y x y ((ir x x).mpr ⟨target px,rfl⟩) ((ir y y).mpr ⟨target qy,rfl⟩)).mp
    exact dense.mono p q x y ((graph p x).mp px).2 ((graph q y).mp qy).2 ((sub.2 p q).mp pq).2.2
  · intro p q x y px qy xy
    have e := (graph p x).mp px
    have h := (graph q y).mp qy
    apply left.compat p q p q ((il p p).mpr ⟨e.1,rfl⟩) ((il q q).mpr ⟨h.1,rfl⟩)
    exact dense.compat p q x y e.2 h.2
      ((right.compat x y x y ((ir x x).mpr ⟨target px,rfl⟩) ((ir y y).mpr ⟨target qy,rfl⟩)).mpr xy)
  · intro q qd _
    obtain ⟨s,z,fs,sz,zq⟩ := dense_at_cut cm hw fa prod hi lo oa le dense hn cut qd
    exact ⟨s,z,(graph s z).mpr ⟨(pre.conditions s).mpr fs,sz⟩,zq⟩

theorem sliced_of_cells (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (cuts : ReadsCuts Z w A δ F) : Sliced Z w A δ F := by
  intro n hn C T pre
  obtain ⟨α,ad,cut⟩ := cuts n hn
  obtain ⟨s,_⟩ := slice_at_cut cm hw od fa prod hi dense hn pre ad cut
  exact ⟨s⟩

/-- The only extra input beyond the global dense graph is the equality
of its finite cells under truncation. There is no target-side generic,
cofinality, bound on reals, extension square or union equality input. -/
theorem product_levy_rstar_of_cells (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (cuts : ReadsCuts Z w A δ F) (gg : Generic_d M P R P G) :
    let H := Push_generic_d Q S F G
    let E := extension_l M Z Q S Q H
    Generic_d M Q S Q H ∧ Pull_generic_d M F H = G ∧
      ∃ f, Relabel Z P R Q S F G H f ∧
        (∀ x, Rp_value_d Z w A P R G x ↔ StandardRStar Z w δ Q S H (f x)) ∧
        ∃ r t X, Rp_name_d Z w A P r ∧ Nmap_d M F r t ∧
          Qval_d M P R P G r X ∧ Qval_d M Q S Q H t (f X) ∧
          ∀ y, E.mem y (f X) ↔ StandardRStar Z w δ Q S H y :=
  product_levy_rstar cm hw od fa prod hi dense (sliced_of_cells cm hw od fa prod hi dense cuts) gg

#print axioms slice_at_cut
#print axioms sliced_of_cells
#print axioms product_levy_rstar_of_cells

end UltimateL.Intro.WeakCollapse.ProductLevy


