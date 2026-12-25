import UltimateL_WoodinProductLevySquare

/-!
# Literal bounded generics and cofinality from density

All indices are in the original object model. A slice is a restriction
of the actual ground dense graph to one finite product, not a choice of
a second generic or of an extension isomorphism. The ordinary cut points
are automatically cofinal; that is not a premise.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}}

/-- A finite product may be presented by any carrier and order satisfying
the native prefix definition. -/
structure Slice (Z : M.Models ZF) (w δ F C T : M.Domain) where
  α : M.Domain
  lt : M.mem α δ
  K : M.Domain
  D : M.Domain
  V : M.Domain
  B : M.Domain
  low : Levy Z w α K D V
  dense : Dmap_d C T C D V D B
  edges : ∀ p q, Entry_d M p q B ↔ M.mem p C ∧ Entry_d M p q F

def Sliced (Z : M.Models ZF) (w A δ F : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∀ C T, Fp_prefix_d Z w A n C T → Nonempty (Slice Z w δ F C T)

variable (cm : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l cm
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A U P R Q S F C T K n : M.Domain} {G H : M.Domain → Prop}

/-- The literal initial collapse is generic and embeds via unchanged names.
In particular this needs no cardinal structure on the height. -/
theorem levy_step {α K₀ D V : M.Domain}
    (low : Levy Z w α K₀ D V) (hi : Levy Z w δ K Q S)
    (oa : M.IsOrdinal α) (ad : M.MemberSubset α δ) (hw : M.IsOmega w)
    (gen : Generic_d M Q S Q H) :
    let H₀ := fun q => M.mem q D ∧ H q
    Generic_d M D V D H₀ ∧ ∃ j, Keep Z D V Q S H₀ H j := by
  intro H₀
  have o := Levy.poset Z low
  have l := Levy.poset Z hi
  obtain ⟨J,r,edge⟩ := initial_embedding cm low hi oa ad hw
  have eq : Pull_generic_d M J H = H₀ := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,hq⟩ => let ⟨hp,e⟩ := (edge p q).mp pq; ⟨hp,e.symm ▸ hq⟩,
      fun ⟨hp,hp'⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,hp'⟩⟩
  have hit := r.pull_inhabited_l o Z gen
  have small := reg_generic_l o l Z r gen hit
  have ext := stage_extension_l o l Z r gen hit
  rw [eq] at small ext
  obtain ⟨j,v,full,inj⟩ := ext
  exact ⟨small,j,inj,full,fun a t ta => v a t t ta
    (nmap_identity_l Z (fun p q => (edge p q).trans (and_congr_right fun _ => eq_comm)) (qval_name_l ta))⟩

/-- Boundedness can be raised along any actual increasing pair of
ordinary cut points. No conclusion is drawn about all endpoint reals. -/
theorem raise_born {α β K₀ D V K₁ D' V' : M.Domain}
    (low : Levy Z w α K₀ D V) (mid : Levy Z w β K₁ D' V')
    (oa : M.IsOrdinal α) (ab : M.MemberSubset α β) (hw : M.IsOmega w)
    (gm : Generic_d M D' V' D' (fun p => M.mem p D' ∧ H p))
    {x : (extension_l M Z Q S Q H).Domain}
    (born : Born Z w D V Q S (fun p => M.mem p D ∧ H p) H x) :
    Born Z w D' V' Q S (fun p => M.mem p D' ∧ H p) H x := by
  obtain ⟨J,r,edge⟩ := initial_embedding cm low mid oa ab hw
  have sub (p) (hp : M.mem p D) : M.mem p D' :=
    (r.domain _ _ ((edge p p).mpr ⟨hp,rfl⟩)).2.2.1
  have cut : (fun p => M.mem p D ∧ (M.mem p D' ∧ H p)) = (fun p => M.mem p D ∧ H p) :=
    funext fun p => propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub p h.1,h.2⟩⟩
  have step := levy_step cm low mid oa ab hw gm
  dsimp only at step
  rw (config := { transparency := .all }) [cut] at step
  obtain ⟨gl,j,keep⟩ := step
  obtain ⟨τ,a,ν,ta,tx,⟨p,t,hp,ck,v⟩,fn⟩ := born
  have zl := preserves_zf_l (Levy.poset Z low) Z gl
  have zm := preserves_zf_l (Levy.poset Z mid) Z gm
  exact ⟨τ,j a,j ν,keep.values a τ ta,tx,⟨p,t,⟨sub p hp.1,hp.2⟩,ck,keep.values ν t v⟩,
    fn0_of_function_l (ZF.modelsKP zm) (image_function_l
      (M:=extension_l M Z D V D (fun p => M.mem p D ∧ H p))
      (N:=extension_l M Z D' V' D' (fun p => M.mem p D' ∧ H p)) j keep.inj keep.full
      (fn0_function_l (ZF.modelsKP zl) fn))⟩

/-- A single ordinary condition forces any initial collapse containing
a refinement to have height at least α. The empty α is handled too. -/
theorem cut_marker (hw : M.IsOmega w) (od : M.IsOrdinal δ) (hi : Levy Z w δ K Q S)
    {α : M.Domain} (ad : M.mem α δ) :
    ∃ q, M.mem q Q ∧ ∀ {β K₀ D V}, Levy Z w β K₀ D V → M.IsOrdinal β → ∀ r, M.mem r D →
      Entry_d M r q S → M.MemberSubset α β := by
  by_cases ne : ∃ a, M.mem a α
  · obtain ⟨a,aa⟩ := ne
    obtain ⟨o,empty,ow⟩ := hw.1.1
    obtain ⟨x,cx⟩ := I.total α o
    have xk := (hi.positions x).mpr ⟨α,ad,o,ow,cx⟩
    have ax := od.transitive α ad a aa
    have fe : Fn_d I w K δ o := ZF.fn_empty_l I Z hw empty
    obtain ⟨q,v,cv,law,funq,entry⟩ := ZF.pfn_insert_l I Z fe.1 xk ax
      (fun ⟨_,y,_,hy⟩ => empty y hy)
    have fq : Fn_d I w K δ q := ⟨funq,ZF.finite_insert_l I Z hw fe.2 law⟩
    have qQ : M.mem q Q := by
      apply (hi.conditions q).mpr
      refine ⟨fq,?_⟩
      rintro b c ⟨y,cy,hy⟩
      rcases (law y).mp hy with old | rfl
      · exact (empty y old).elim
      obtain ⟨rfl,rfl⟩ := I.injective ((prep_kpair_iff_l Z.1 I _ _ _).mpr cy) cv
      exact ⟨α,ad,o,ow,(prep_kpair_iff_l Z.1 I _ _ _).mp cx,aa⟩
    refine ⟨q,qQ,?_⟩
    intro β K₀ D V low ob r rd edge
    obtain ⟨b,cb,hb⟩ := entry
    have xr : Entry_d M x a r := ⟨b,(prep_kpair_iff_l Z.1 I _ _ _).mp cb,
      ((hi.order r q).mp edge).2.2 b hb⟩
    obtain ⟨γ,gβ,m,_,cg,_⟩ := ((low.conditions r).mp rd).2 x a xr
    have eq := (kpair_injective_l M ((prep_kpair_iff_l Z.1 I _ _ _).mp cx) cg).1
    have ab : M.mem α β := eq.symm ▸ gβ
    exact ob.transitive.memberSubset ab
  · obtain ⟨q,hq,_⟩ := Levy.top Z hw hi
    exact ⟨q,hq,fun _ _ _ _ _ a ha => (ne ⟨a,ha⟩).elim⟩


/-- No independent cofinality assumption on the target blocks. The
dense image must refine a condition recording each nonempty coordinate. -/
theorem slice_cofinal (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S) (dense : Dmap_d P R P Q S Q F)
    (blocks : Sliced Z w A δ F) {α : M.Domain} (ad : M.mem α δ) :
    ∃ n C T, M.mem n w ∧ Fp_prefix_d Z w A n C T ∧
      ∃ s : Slice Z w δ F C T, M.MemberSubset α s.α := by
  obtain ⟨q,qQ,marker⟩ := cut_marker cm hw od hi ad
  obtain ⟨p,y,py,yq⟩ := dense.dense q qQ (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) Q (h ▸ qQ))
  obtain ⟨n,hn,atn⟩ := (prod.conditions p).mp (dense.domain p y py).1.1
  obtain ⟨C,T,_,pre⟩ := prod.stage_l Z hw hn fa
  obtain ⟨s⟩ := blocks n hn C T pre.stage
  have py' := (s.edges p y).mpr ⟨(pre.stage.conditions p).mpr atn,py⟩
  exact ⟨n,C,T,hn,pre.stage,s,marker s.low (od.mem s.lt) y (s.dense.domain p y py').2.1 yq⟩

/-- Both filters here are **literal** restrictions, and f is the
preselected name isomorphism of the two full extensions. -/
theorem slice_match (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (fa : M.IsSetFunctionFromTo I A w U) (prod : Fp_product_d Z w A P R)
    (hi : Levy Z w δ K Q S)
    (gg : Generic_d M P R P G) (hg : Generic_d M Q S Q H)
    (pull : Pull_generic_d M F H = G)
    {f} (full : Relabel Z P R Q S F G H f)
    (hn : M.mem n w) (pre : Fp_prefix_d Z w A n C T) (s : Slice Z w δ F C T) :
    let U₀ := fun p => M.mem p C ∧ G p
    let V₀ := fun q => M.mem q s.D ∧ H q
    Generic_d M C T C U₀ ∧ Generic_d M s.D s.V s.D V₀ ∧
    ∃ i j g, Keep Z C T P R U₀ G i ∧ Keep Z s.D s.V Q S V₀ H j ∧
      Relabel Z C T s.D s.V s.B U₀ V₀ g ∧
      (∀ a, f (i a) = j (g a)) ∧
      ∀ x, Born Z w C T P R U₀ G x ↔ Born Z w s.D s.V Q S V₀ H (f x) := by
  intro U₀ V₀
  obtain ⟨gl,i,inj,all,vals,_⟩ := pre.extension_l Z prod hw hn fa gg
  have left : Keep Z C T P R U₀ G i := ⟨inj,all,vals⟩
  obtain ⟨gr,j,right⟩ := levy_step cm s.low hi (od.mem s.lt) (od.transitive.memberSubset s.lt) hw hg
  obtain ⟨_,g,stage⟩ := relabel_of_pull Z (pre.order_l Z) (Levy.poset Z s.low) s.dense gr
    (cut_pull s.dense s.edges pull)
  have square := commute Z full stage left right s.edges
  have zl := preserves_zf_l (pre.order_l Z) Z gl
  have zr := preserves_zf_l (Levy.poset Z s.low) Z gr
  exact ⟨gl,gr,i,j,g,left,right,stage,square,born_iff_relabel Z zl zr full stage left right square⟩

#print axioms levy_step
#print axioms raise_born
#print axioms cut_marker
#print axioms slice_cofinal
#print axioms slice_match

end UltimateL.Intro.WeakCollapse.ProductLevy
