import UltimateL_CaptureSeed
import YesMetaZFC.Model.Forcing.Embedding.Rank
import YesMetaZFC.SetTheory.InaccessibleHierarchy
import UltimateL_ReadSequences
import YesMetaZFC.Model.Forcing.Stage.Extension
import YesMetaZFC.Model.Forcing.Stage.NameMap.Identity
import YesMetaZFC.Model.Forcing.Ground.RealGround
import YesMetaZFC.SetTheory.Pmax.Prep.LevyChainCond

/-! # Bounded capture of arbitrary checked rows in the ordinary Lévy collapse

The range bound X is unrestricted. Only the conditions supporting the
lookup table live below the bounded stage; no rank bound for the checked
values, and no external well-foundedness, is needed. -/

namespace UltimateL.Sealing.Levy.CheckedRows
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w α δ K₀ P₀ U₀ K P U : M.Domain}
    (low : Levy Z w α K₀ P₀ U₀) (high : Levy Z w δ K P U)
include low high

/-- Every finite condition at the shorter ordinal is literally a condition
at the larger ordinal. -/
private theorem initial_carrier (incl : M.MemberSubset α δ) :
    M.MemberSubset P₀ P := by
  intro p hp
  obtain ⟨fn,values⟩ := (low.conditions p).mp hp
  have vals : LevyValues w δ p := by
    intro x y ent
    obtain ⟨β,bα,n,nw,code,yβ⟩ := values x y ent
    exact ⟨β,incl β bα,n,nw,code,yβ⟩
  refine (high.conditions p).mpr ⟨⟨⟨fn.1.1,?_⟩,fn.2⟩,vals⟩
  intro x y ent
  obtain ⟨β,bα,n,nw,code⟩ := (low.positions x).mp (fn.1.2 x y ent).1
  exact ⟨(high.positions x).mpr ⟨β,incl β bα,n,nw,code⟩,
    incl y (fn.1.2 x y ent).2⟩

/-- Restrict any large condition to its graph at the old coordinates.
Every low condition below that restriction is compatible with the high
condition in the actual larger forcing. -/
private theorem initial_reduction (oh : M.IsOrdinal α) (incl : M.MemberSubset α δ) (hw : M.IsOmega w) {p : M.Domain}
    (hp : M.mem p P) :
    ∃ r, M.mem r P₀ ∧ M.MemberSubset r p ∧
      ∀ q, Entry_d M q r U₀ → Cmp_d M P U P p q := by
  have ext := Z.1
  have zf := Z
  obtainₛ r, restrict := ⟪a ∈ p | ∃ x ∈ K₀, ∃ y, kpair_sat_l(a,x,y)⟫
  have sub : M.MemberSubset r p := fun a ha => ((restrict a).mp ha).1
  obtain ⟨fn,values⟩ := (high.conditions p).mp hp
  have has {x y : M.Domain} (ent : Entry_d M x y r) :
      Entry_d M x y p ∧ M.mem x K₀ := by
    obtain ⟨a,pa,hr⟩ := ent
    obtain ⟨ha,x',hx,y',pa'⟩ := (restrict a).mp hr
    have eq := (kpair_injective_l M pa pa').1
    exact ⟨⟨a,pa,ha⟩,eq.symm ▸ hx⟩
  have valr : LevyValues w α r := by
    intro x y en
    obtain ⟨ent,xK⟩ := has en
    obtain ⟨β,bδ,n,nw,code,yβ⟩ := values x y ent
    obtain ⟨γ,gα,m,mw,code'⟩ := (low.positions x).mp xK
    have eq := (kpair_injective_l M code ((prep_kpair_iff_l Z.1 I _ _ _).mp code')).1
    exact ⟨β,eq.symm ▸ gα,n,nw,code,yβ⟩
  have rf : Fn_d I w K₀ α r := by
    refine ⟨⟨(pfn_subset_l I fn.1 sub).1,?_⟩,ZF.finite_subset_l I Z fn.2 sub⟩
    rintro x y ⟨a,pa,ha⟩
    obtain ⟨β,bα,n,nw,code,yβ⟩ := valr x y
      ⟨a,(prep_kpair_iff_l Z.1 I _ _ _).mp pa,ha⟩
    exact ⟨(low.positions x).mpr ⟨β,bα,n,nw,(prep_kpair_iff_l Z.1 I _ _ _).mpr code⟩,
      oh.transitive β bα y yβ⟩
  refine ⟨r,(low.conditions r).mpr ⟨rf,valr⟩,sub,?_⟩
  intro q qr
  have hq := ((low.order q r).mp qr).1
  apply compatible_of_agree C hw high hp (initial_carrier C low high incl q hq)
  intro x y z yp zq
  obtain ⟨a,pa,ha⟩ := yp
  have xK := ((low.conditions q).mp hq).1.1.2 x z zq |>.1
  have ar : M.mem a r := (restrict a).mpr ⟨ha,x,xK,y,(prep_kpair_iff_l Z.1 I _ _ _).mp pa⟩
  obtain ⟨b,pb,hb⟩ := zq
  exact ((low.conditions q).mp hq).1.1.1.2 x y z
    ⟨a,pa,((low.order q r).mp qr).2.2 a ar⟩ ⟨b,pb,hb⟩


/-- A ground set witnessing the complete embedding. The graph maps every
low condition to the very same finite function in the large poset. -/
theorem initial_embedding (oh : M.IsOrdinal α) (incl : M.MemberSubset α δ) (hw : M.IsOmega w) :
    ∃ F, Reg_embed_d M P₀ U₀ P₀ P U P F ∧
      ∀ p q, Entry_d M p q F ↔ M.mem p P₀ ∧ p = q := by
  have zf := Z
  obtainₛ F, rel, id := ⟪p, q ∈ P₀ | p ⊆ q ∧ q ⊆ p⟫ using (I)
  have edge (p q : M.Domain) : Entry_d M p q F ↔ M.mem p P₀ ∧ p = q :=
    (id p q).trans ⟨fun h => ⟨h.1,Z.1.eq_of_same_members p q (fun a => ⟨h.2.2.1 a,h.2.2.2 a⟩)⟩,
      by rintro ⟨hp,rfl⟩; exact ⟨hp,hp,fun _ h => h,fun _ h => h⟩⟩
  have sub := initial_carrier C low high incl
  have proper (B a : M.Domain) (mem : M.mem a B) : a ≠ B :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ mem)
  refine ⟨F,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,edge⟩
  · intro a ha
    obtain ⟨x,y,pair⟩ := rel.1 a ha
    exact ⟨x,y,(prep_kpair_iff_l Z.1 I _ _ _).mp pair⟩
  · exact fun p hp _ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩⟩
  · intro p x px
    obtain ⟨hp,rfl⟩ := (edge p x).mp px
    exact ⟨hp,proper _ _ hp,sub _ hp,proper _ _ (sub _ hp)⟩
  · intro p x y px py
    exact ((edge p x).mp px).2.symm.trans ((edge p y).mp py).2
  · intro p q x px qx
    exact ((edge p x).mp px).2.trans ((edge q x).mp qx).2.symm
  · intro p q x y px qy
    obtain ⟨hp,rfl⟩ := (edge p x).mp px
    obtain ⟨hq,rfl⟩ := (edge q y).mp qy
    exact ⟨fun h => (low.order p q).mpr ⟨hp,hq,((high.order p q).mp h).2.2⟩,
      fun h => (high.order p q).mpr ⟨sub _ hp,sub _ hq,((low.order p q).mp h).2.2⟩⟩
  · intro p q x y px qy
    obtain ⟨hp,rfl⟩ := (edge p x).mp px
    obtain ⟨hq,rfl⟩ := (edge q y).mp qy
    refine ⟨?_,?_⟩
    · rintro ⟨s,⟨hs,_,sp⟩,sq⟩
      apply compatible_of_agree C hw low hp hq
      rintro a b c ⟨m,pm,hm⟩ ⟨n,pn,hn⟩
      exact ((high.conditions s).mp hs).1.1.1.2 a b c
        ⟨m,pm,((high.order s p).mp sp).2.2 m hm⟩
        ⟨n,pn,((high.order s q).mp sq).2.2 n hn⟩
    · rintro ⟨s,⟨hs,_,sp⟩,sq⟩
      exact ⟨s,⟨sub s hs,proper _ _ (sub s hs),(high.order s p).mpr
        ⟨sub s hs,sub p hp,((low.order s p).mp sp).2.2⟩⟩,
        (high.order s q).mpr ⟨sub s hs,sub q hq,((low.order s q).mp sq).2.2⟩⟩
  · intro p hp _
    obtain ⟨r,hr,_,reduce⟩ := initial_reduction C low high oh incl hw hp
    refine ⟨r,hr,proper _ _ hr,?_⟩
    intro q y qy qr
    have eq := ((edge q y).mp qy).2
    exact eq ▸ reduce q qr

/-- Restrict an actual ground-generic larger collapse to its bounded
coordinates, with no external well-foundedness assumption. -/
private theorem initial_generic (oh : M.IsOrdinal α) (incl : M.MemberSubset α δ) (hw : M.IsOmega w)
    {G : M.Domain → Prop} (g : Generic_d M P U P G) :
    Generic_d M P₀ U₀ P₀ (fun p => M.mem p P₀ ∧ G p) := by
  obtain ⟨F,embed,edge⟩ := initial_embedding C low high oh incl hw
  have eq : Pull_generic_d M F G = (fun p => M.mem p P₀ ∧ G p) := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,e⟩ := (edge p q).mp pq; ⟨hp,e.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  rw [←eq]
  exact reg_generic_l (Levy.poset Z low) (Levy.poset Z high) Z embed g
    (embed.pull_inhabited_l (Levy.poset Z low) Z g)

omit low high C in
private theorem transitive_pair {T p x y : M.Domain} (tr : M.TransitiveSet T)
    (hp : M.mem p T) (pair : KPair_d M p x y) : M.mem x T ∧ M.mem y T := by
  obtain ⟨s,t,hs,ht,he⟩ := pair
  exact ⟨tr s (tr p hp s ((he s).mpr (.inl rfl))) x ((hs x).mpr rfl),
    tr t (tr p hp t ((he t).mpr (.inr rfl))) y ((ht y).mpr (.inr rfl))⟩

/-- Every condition in a bounded checked rank already lies in the
initial collapse once its height reaches that rank. -/
private theorem initial_at_rank {β W p : M.Domain} (od : M.IsOrdinal δ) (oa : M.IsOrdinal α)
    (bα : M.MemberSubset β α) (rW : V_d I β W) (hp : M.mem p P) (pW : M.mem p W) :
    M.mem p P₀ := by
  obtain ⟨fn,v⟩ := (high.conditions p).mp hp
  have tr := v_transitive_l I rW
  have val : LevyValues w α p := by
    intro x y h
    obtain ⟨a,pa,ha⟩ := h
    obtain ⟨γ,gδ,n,nw,coord,yγ⟩ := v x y ⟨a,pa,ha⟩
    have xW := (transitive_pair tr (tr p pW a ha) pa).1
    have γW := (transitive_pair tr xW coord).1
    exact ⟨γ,bα γ (ZF.v_ordinal_height_l Z rW (od.mem gδ) γW),n,nw,coord,yγ⟩
  refine (low.conditions p).mpr ⟨⟨⟨fn.1.1,?_⟩,fn.2⟩,val⟩
  rintro x y ⟨a,pa,ha⟩
  obtain ⟨γ,gα,n,nw,coord,yγ⟩ := val x y ⟨a,(prep_kpair_iff_l Z.1 I _ _ _).mp pa,ha⟩
  exact ⟨(low.positions x).mpr ⟨γ,gα,n,nw,(prep_kpair_iff_l Z.1 I _ _ _).mpr coord⟩,
    oa.transitive γ gα y yγ⟩


omit low
section Rows
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "O" => Levy.poset Z high
local_alias "ZE" => preserves_zf_l O Z g
variable (e : FullMap M E)
variable (ground : ∀ a, Gval_d M P U P G a (e.map a))
variable {X : M.Domain} {a : E.Domain}

/-- A witness includes the bounded generic and compatibility of the
very same name with the larger model. -/
def CapturedRow : Prop :=
    ∃ α, M.mem α δ ∧ ∃ K₀ P₀ U₀, Levy Z w α K₀ P₀ U₀ ∧
      let H := fun p => M.mem p P₀ ∧ G p
      let D := extension_l M Z P₀ U₀ P₀ H
      Generic_d M P₀ U₀ P₀ H ∧
      ∃ (j : FullMap M D) (i : FullMap D E),
        (∀ x, Gval_d M P₀ U₀ P₀ H x (j.map x)) ∧
        (∀ x, i.map (j.map x) = e.map x) ∧
        ∃ (τ : M.Domain) (b : D.Domain),
          Qval_d M P₀ U₀ P₀ H τ b ∧ Qval_d M P U P G τ a ∧
          Fn0_d (j.map w) (j.map X) b ∧ i.map b = a

include g high ground in
/-- The actual longer generic restricted to some ordinary bounded
initial Lévy forcing already evaluates the same checked row. The
single small-poset name works literally in the larger extension, and
the canonical full stage embedding takes its value to the given row. -/
theorem capture_of_bounded_hits (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (bounded : BoundedHits C w δ P U G) (row : Fn0_d (e.map w) (e.map X) a) :
    CapturedRow C (w := w) (δ := δ) (X := X) e (a := a) := by
  obtain ⟨α,W,Y,T,aδ,rW,table⟩ := bounded.read C O g e ground row
  have oa := od.mem aδ
  have aSub := od.transitive α aδ
  obtain ⟨K₀,P₀,U₀,low⟩ := levy_exists Z w α
  let H := fun p => M.mem p P₀ ∧ G p
  let D := extension_l M Z P₀ U₀ P₀ H
  let OL := Levy.poset Z low
  have gl : Generic_d M P₀ U₀ P₀ H := initial_generic C low high oa aSub hw g
  have ZD := preserves_zf_l OL Z gl
  obtain ⟨F,reg,edge⟩ := initial_embedding C low high oa aSub hw
  have same : Pull_generic_d M F G = H := by
    funext p
    apply propext
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,eq⟩ := (edge p q).mp pq; ⟨hp,eq.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have lift := stage_extension_l OL O Z reg g (same.symm ▸ gl.inhabited)
  rw [same] at lift
  obtain ⟨i₀,value,full,inj⟩ := lift
  let i : FullMap D E := ⟨i₀,inj,full⟩
  have idF (p q : M.Domain) : Entry_d M p q F ↔ M.mem p P₀ ∧ q = p :=
    (edge p q).trans (and_congr_right fun _ => eq_comm)
  have keep {b : D.Domain} {τ : M.Domain} (qb : Qval_d M P₀ U₀ P₀ H τ b) :
      Qval_d M P U P G τ (i.map b) :=
    value b τ τ qb (nmap_identity_l Z idF (qval_name_l qb))
  obtain ⟨p,gp⟩ := gl.inhabited
  obtain ⟨j₀,checks,fullJ,injJ⟩ := check_map_l OL Z gl gp
  let j : FullMap M D := ⟨j₀,injJ,fullJ⟩
  have jg x : Gval_d M P₀ U₀ P₀ H x (j.map x) :=
    (gval_check_map_l OL Z gl gp j₀ checks x (j.map x)).mpr rfl
  have commute x : i.map (j.map x) = e.map x := by
    obtain ⟨p,τ,hp,ck,val⟩ := jg x
    have Gv : Gval_d M P U P G x (i.map (j.map x)) := ⟨p,τ,hp.2,ck,keep val⟩
    exact Gv.unique_l O Z g (ground x)
  obtain ⟨hit,readHit,_⟩ := gl.value_set_l Z OL j.map jg
  let Y' := j.map Y
  let W' := j.map W
  let T' := j.map T
  let hZF := ZD
  have ext := ZD.1
  obtainₛ b,read := ⟪t ∈ Y' | ∃ p ∈ W', p ∈ hit ∧ entry_sat_l(p,t,T')⟫
  have ei := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) ZD.1
  have eq : i.map b = a := by
    apply ZE.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain ⟨y,lowMem,rfl⟩ := (i.full b y).mp hy
      obtain ⟨yY,p,pW,ph,edge⟩ := (read y).mp lowMem
      obtain ⟨t,ty,rfl⟩ := (j.full Y y).mp yY
      obtain ⟨p,gp,rfl⟩ := (readHit p).mp ph
      exact (table _).mpr ⟨p,t,gp.2,j.mem.mp pW,ty,(ei p t T).mpr edge,(commute t).symm⟩
    · intro hy
      obtain ⟨p,t,gp,pW,ty,edge,rfl⟩ := (table y).mp hy
      have hp := initial_at_rank C low high od oa (fun _ h => h) rW (g.proper p gp).1 pW
      exact (i.full b _).mpr ⟨j.map t,(read _).mpr ⟨j.mem.mpr ty,j.map p,j.mem.mpr pW,
        (readHit _).mpr ⟨p,⟨hp,gp⟩,rfl⟩,(ei p t T).mp edge⟩,commute t⟩
  have fnb : Fn0_d (j.map w) (j.map X) b :=
    (fe_fn_image_l ZD.1 ZE.1 i.map i.inj i.full _ _ _).mpr (by simpa only [commute,eq] using row)
  obtain ⟨τ,_,qb⟩ := value_name_l b
  exact ⟨α,aδ,K₀,P₀,U₀,low,gl,j,i,jg,commute,τ,b,qb,eq ▸ keep qb,fnb,eq⟩

omit high in
private theorem hartogs_below_strong_limit (hw : M.IsOmega w)
    (wδ : M.mem w δ) (od : M.IsOrdinal δ) (sl : M.IsStrongLimitCardinal I δ)
    {κ : M.Domain} (hk : M.IsHartogsNumber I κ w) :
    M.mem w κ ∧ M.mem κ δ := by
  have hZF := Z
  have kp := ZF.modelsKP Z
  obtain ⟨id,hid⟩ := ZF.exists_identityBijection Z I w
  have wk := (hk.2 _ (hw.isOrdinal kp)).mpr ⟨id,hid.1⟩
  obtainₛ Pow,pow := ⟪𝒫(w)⟫
  obtain ⟨μ,mδ,bound⟩ := ZF.ordinal_small_bound_l I Z od (sl.2 w wδ Pow pow)
  have oμ := od.mem mδ
  refine ⟨wk,?_⟩
  rcases KP.ordinal_trichotomy_l kp oμ hk.1 with rfl | mk | km
  · exact mδ
  · have sw := (hk.2 μ oμ).mp mk
    obtain ⟨f,hf⟩ := bound
    obtain ⟨g,hg⟩ := sw
    have bad := ZF.exists_compositionInjection Z I hf hg
    exact False.elim ((ZF.cardinalLess_powerSet Z I pow).2
      (ZF.equinumerous_of_cardinalLessOrEqual Z I (ZF.exists_singletonInjectionToPowerSet Z I pow) bad))
  · exact od.transitive μ mδ κ km

include high in
/-- The finite-condition Lévy collapse at an inaccessible height
has ground rank support and the strict chain condition. The comparison
with countable conditions is used for antichains only. -/
theorem inaccessible_carrier_chain (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {V : M.Domain}
    (rank : V_d I δ V) :
    M.MemberSubset P V ∧ ∀ A, Antichain_d M P U P A → M.CardinalLess I A δ := by
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber Z I w
  obtain ⟨wk,kδ⟩ := hartogs_below_strong_limit C hw wδ reg.isCardinal.1 sl hκ
  obtain ⟨B,R,big⟩ := lcoll_on_exists_l Z w κ δ
  obtain ⟨sub,_⟩ := lcoll_v_eta_equinum_l C hw wδ hκ kδ reg sl rank big
  have incl := finite_in_countable C hw high hκ wk big
  exact ⟨fun p hp => sub p (incl p hp),fun A anti =>
    lcoll_eta_cc_l C hw wδ hκ kδ reg sl rank big (lifts_antichain C hw high hκ wk big anti)⟩

include high in
/-- Every actual condition hits a proper initial collapse that also
extends any previously specified smaller height. Only its finite
coordinates are bounded; the names being forced may have arbitrary rank. -/
theorem condition_after_cut (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (aδ : M.mem α δ) {p : M.Domain} (hp : M.mem p P) :
    ∃ β, M.mem β δ ∧ M.MemberSubset α β ∧
      ∀ K' P' U', Levy Z w β K' P' U' → M.mem p P' := by
  obtain ⟨V,r⟩ := ZF.v_exists_l I Z sl.1.1
  obtain ⟨carrier,_⟩ := inaccessible_carrier_chain C high hw wδ reg sl r
  obtain ⟨η,W,eδ,v,pw⟩ := (ZF.v_limit_mem_l I Z r reg.isLimitOrdinal.2.2 p).mp (carrier p hp)
  have oa := sl.1.1.mem aδ
  have oe := sl.1.1.mem eδ
  by_cases le : M.MemberSubset α η
  · exact ⟨η,eδ,le,fun _ _ _ l => initial_at_rank C l high sl.1.1 oe (fun _ h => h) v hp pw⟩
  · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa oe with eq | lt | gt
    · exact (le (eq ▸ fun _ h => h)).elim
    · exact (le (oe.transitive.memberSubset lt)).elim
    · exact ⟨α,aδ,(fun _ h => h),fun _ _ _ l => initial_at_rank C l high sl.1.1 oa
        (oa.transitive.memberSubset gt) v hp pw⟩

include g high ground in
/-- At an inaccessible height, a countable sequence of *any* checked
ground objects occurs in one proper initial stage of the actual
ordinary collapse. In particular this applies to checked measures of
arbitrarily high rank (the rank bound concerns conditions only). -/
theorem capture_at_inaccessible (hw : M.IsOmega w) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (row : Fn0_d (e.map w) (e.map X) a) :
    CapturedRow C (w := w) (δ := δ) (X := X) e (a := a) := by
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨sub,cc⟩ := inaccessible_carrier_chain C high hw wδ reg sl rank
  exact capture_of_bounded_hits C high g e ground hw reg.isCardinal.1
    (bounded_hits_of_chain C hw wδ reg rank O sub cc g) row

end Rows

#print axioms capture_of_bounded_hits
#print axioms inaccessible_carrier_chain
#print axioms capture_at_inaccessible

end UltimateL.Sealing.Levy.CheckedRows


/-! # Elementary lift through an ordinary bounded Lévy initial collapse

The small-size hypotheses of the elementary forcing lift follow for this
exact collapse from the supercompact's inaccessibility. The old generic is
the actual restriction of the given larger Lévy generic.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open UltimateL.Sealing.Levy.CheckedRows

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
  {C : M.Models ZFC} {D : N.Models ZFC} {j : M.Domain → N.Domain}
  {δ T : M.Domain} {s : N.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "ZN" => ZFC.models_zf_l D
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem Seed.pe_l (h : Seed C D δ T j s) : Pe_d j :=
  fun φ fc env => (h.el φ fc env (image_env_l j env) (fun _ => rfl)).symm

private theorem Seed.power_image_l (h : Seed C D δ T j s) {A Q : M.Domain}
    (pow : M.IsPowerSetOf Q A) : N.IsPowerSetOf (j Q) (j A) := by
  let env : Env M 2 := ⟨Fin.cases Q (fun _ => A),fun _ => Q⟩
  exact (Formula.satisfies_isPowerSet_iff (image_env_l j env) (.bound 0) (.bound 1)).mp
    ((h.pe_l (Formula.isPowerSet (.bound 0) (.bound 1))
      (Formula.isPowerSet_freeClosed _ _ rfl rfl) env).mp
        ((Formula.satisfies_isPowerSet_iff env (.bound 0) (.bound 1)).mpr pow))

private theorem small_of_mem_rank {w V X : M.Domain} (hw : M.IsOmega w)
    (wδ : M.mem w δ) (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    (rank : V_d I δ V) (xV : M.mem X V) : M.CardinalLess I X δ := by
  obtain ⟨μ,mδ,f,hf⟩ := ZFC.inaccessible_member_small_l C hw wδ reg sl rank xV
  obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive μ mδ)
  refine ⟨ZF.exists_compositionInjection Z I hf hg,?_⟩
  intro eq
  obtain ⟨i,hi⟩ := eq.symm Z I
  exact ZF.cardinal_not_le_member_l I Z reg.isCardinal mδ
    (ZF.exists_compositionInjection Z I hi.1 hf)

private theorem bounded_levy_rank {w α K P U V : M.Domain}
    (lim : M.IsLimitOrdinal δ) (wδ : M.mem w δ) (aδ : M.mem α δ)
    (rank : V_d I δ V) (low : Levy Z w α K P U) : M.mem P V := by
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  have aV := ZF.v_ordinal_mem_l I Z rank aδ
  have kV := ZF.v_product_mem_l I Z rank lim aV wV low.positions
  obtain ⟨X,cart⟩ := ZF.exists_cartesianProduct Z I K α
  have xV := ZF.v_product_mem_l I Z rank lim kV aV cart
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z X
  have qV := v_power_mem_l I rank lim xV pow
  apply v_subset_mem_l I rank qV
  intro p hp
  have fn := ((low.conditions p).mp hp).1.1
  apply (pow p).mpr
  intro a ha
  obtain ⟨x,y,pair⟩ := fn.1.1 a ha
  have xy := fn.2 x y ⟨a,pair,ha⟩
  exact (cart a).mpr ⟨x,xy.1,y,xy.2,pair⟩

/-- The image of the actual restricted ordinary Lévy generic is target
generic and lifts the seed embedding elementarily on the name quotients.
The graph of name evaluation is preserved by the same lifted map. -/
theorem Seed.lift_bounded_levy (h : Seed C D δ T j s)
    (sc : UltimateL.Intro.SupercompactAt I δ) {w α K P U L B R : M.Domain}
    (hw : M.IsOmega w) (wδ : M.mem w δ) (aδ : M.mem α δ)
    (low : Levy Z w α K P U) (high : Levy Z w δ L B R)
    {G : M.Domain → Prop} (generic : Generic_d M B R B G) :
    let H := fun p => M.mem p P ∧ G p
    let H' := Em_generic_d j H
    let E := extension_l M Z P U P H
    let F := extension_l N ZN (j P) (j U) (j P) H'
    Generic_d N (j P) (j U) (j P) H' ∧
      ∃ f : E.Domain → F.Domain,
        Pe_d f ∧ Function.Injective f ∧
        (∀ t x, Qval_d M P U P H t x →
          Qval_d N (j P) (j U) (j P) H' (j t) (f x)) ∧
        ∃ a : M.Domain → E.Domain, ∃ b : N.Domain → F.Domain,
          (∀ x, Gval_d M P U P H x (a x)) ∧
          (∀ y, Gval_d N (j P) (j U) (j P) H' y (b y)) ∧
          ∀ x, f (a x) = b (j x) := by
  let H := fun p => M.mem p P ∧ G p
  let H' := Em_generic_d j H
  let E := extension_l M Z P U P H
  let F := extension_l N ZN (j P) (j U) (j P) H'
  obtain ⟨reg,sl,lim⟩ := UltimateL.Prelim.inaccessible C sc
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have pV := bounded_levy_rank (C := C) lim wδ aδ rank low
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z P
  have qV := v_power_mem_l I rank lim pV pow
  have smallP := small_of_mem_rank (C := C) hw wδ reg sl rank pV
  have smallQ := small_of_mem_rank (C := C) hw wδ reg sl rank qV
  have gen := initial_generic C low high (reg.isCardinal.1.mem aδ)
    (reg.isCardinal.1.transitive α aδ) hw generic
  have subs (A : N.Domain) (sub : N.MemberSubset A (j P)) : ∃ X, j X = A := by
    obtain ⟨X,_,e⟩ := (h.full Q smallQ A).mp ((h.power_image_l pow A).mpr sub)
    exact ⟨X,e⟩
  let O := Levy.poset Z low
  let O' := em_order_l Z.1 ZN.1 j h.pe_l O
  have g : Generic_d N (j P) (j U) (j P) H' :=
    em_generic_l Z.1 (ZF.modelsKP ZN) j h.pe_l gen
      (fun q => (h.full P smallP q).mp) subs
  have accepted (p : M.Domain) (hp : H p) : H' (j p) := ⟨p,hp,rfl⟩
  let f : E.Domain → F.Domain :=
    em_lift_l Z.1 ZN.1 j h.pe_l accepted (P := P) (R := U) (z := P)
  refine ⟨g,f,?_,em_lift_injective_l Z ZN j h.pe_l accepted O gen g,
    fun _ _ => em_lift_value_l Z.1 ZN.1 j h.pe_l accepted,?_⟩
  · intro n φ fc ρ
    exact em_lift_elementary_l Z ZN j h.pe_l accepted O gen g φ fc ρ
  · obtain ⟨p,hp⟩ := gen.inhabited
    obtain ⟨a,b,ha,hb,eq⟩ := em_lift_ground_l Z ZN j h.pe_l accepted O gen g hp
    exact ⟨a,b,fun x => (gval_check_map_l O Z gen hp a ha x (a x)).mpr rfl,
      fun y => (gval_check_map_l O' ZN g (accepted p hp) b hb y (b y)).mpr rfl,eq⟩

#print axioms Seed.lift_bounded_levy
end UltimateL.CaptureModel
