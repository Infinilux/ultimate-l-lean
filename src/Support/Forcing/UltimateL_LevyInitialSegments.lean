import UltimateL_LevyChain
import YesMetaZFC.Model.Forcing.Stage.Extension
import UltimateL_SharedCuts

/-! # Genuine initial subforcings of Poveda's Lévy collapse

These embeddings refer to the actual finite functions in the generalized
Lévy collapse of §3.7. Restricting a condition to `α × ω` is a reduction;
this is stronger than mere inclusion of the sets of conditions.
-/

namespace UltimateL.Sealing.Levy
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
theorem initial_carrier (incl : M.MemberSubset α δ) :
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
theorem initial_reduction (oh : M.IsOrdinal α) (incl : M.MemberSubset α δ) (hw : M.IsOmega w) {p : M.Domain}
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
theorem initial_generic (oh : M.IsOrdinal α) (incl : M.MemberSubset α δ) (hw : M.IsOmega w)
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

#print axioms initial_embedding
#print axioms initial_generic


omit low high C in
private theorem transitive_pair {T p x y : M.Domain} (tr : M.TransitiveSet T)
    (hp : M.mem p T) (pair : KPair_d M p x y) : M.mem x T ∧ M.mem y T := by
  obtain ⟨s,t,hs,ht,he⟩ := pair
  exact ⟨tr s (tr p hp s ((he s).mpr (.inl rfl))) x ((hs x).mpr rfl),
    tr t (tr p hp t ((he t).mpr (.inr rfl))) y ((ht y).mpr (.inr rfl))⟩

/-- Every condition in a bounded checked rank already lies in the
initial collapse once its height reaches that rank. -/
theorem initial_at_rank {β W p : M.Domain} (od : M.IsOrdinal δ) (oa : M.IsOrdinal α)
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

omit high in
/-- Weaker graphs stay at the same initial height. -/
theorem initial_weaken {p q : M.Domain} (hp : M.mem p P₀) (sub : M.MemberSubset q p) :
    M.mem q P₀ := by
  obtain ⟨fn,v⟩ := (low.conditions p).mp hp
  refine (low.conditions q).mpr ⟨⟨pfn_subset_l I fn.1 sub,ZF.finite_subset_l I Z fn.2 sub⟩,?_⟩
  rintro x y ⟨a,pa,ha⟩
  exact v x y ⟨a,pa,sub a ha⟩

/-- An external cofinal sequence of genuine bounded generics. The datum
does not assume that their union is generic, or that any real agrees. -/
structure CofinalInitials (w δ : M.Domain) where
  height : Nat → M.Domain
  coords : Nat → M.Domain
  carrier : Nat → M.Domain
  order : Nat → M.Domain
  stage : ∀ n, Levy Z w (height n) (coords n) (carrier n) (order n)
  ordinal : ∀ n, M.IsOrdinal (height n)
  below : ∀ n, M.mem (height n) δ
  cofinal : ∀ β, M.mem β δ → ∃ n, M.mem β (height n)
  monotone : ∀ i j, i ≤ j → M.MemberSubset (height i) (height j)
  filter : Nat → M.Domain → Prop
  generic : ∀ n, Generic_d M (carrier n) (order n) (carrier n) (filter n)
  agrees : ∀ i j, i ≤ j → ∀ p, M.mem p (carrier i) → (filter i p ↔ filter j p)


omit low in
/-- Assemble the actual unbounded Lévy generic. A ground maximal
antichain inside a dense requirement is captured in a single bounded
stage. Thus the conclusion is full ground genericity, not just meeting
a list of externally chosen finite tests. -/
theorem CofinalInitials.realize (h : CofinalInitials C w δ) (hw : M.IsOmega w)
    {V : M.Domain} (wd : Woodin_d I δ) (rank : V_d I δ V) :
    Generic_d M P U P (fun p => ∃ n, h.filter n p) := by
  have zf := Z
  have hwoodin := wd
  obtain ⟨ω,_,how,above,reg,_,_,_⟩ := hwoodin
  have wdω : M.mem w δ := how.eq_l Z.1 hw ▸ above
  have od := reg.isCardinal.1
  let osh := Levy.poset Z high
  have lower (n : Nat) : M.MemberSubset (h.height n) δ := od.transitive _ (h.below n)
  have carrier (n : Nat) : M.MemberSubset (h.carrier n) P :=
    initial_carrier C (h.stage n) high (lower n)
  have grow {i j : Nat} (le : i ≤ j) : M.MemberSubset (h.carrier i) (h.carrier j) :=
    initial_carrier C (h.stage i) (h.stage j) (h.monotone i j le)
  have proper (B a : M.Domain) (mem : M.mem a B) : a ≠ B :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ mem)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro p ⟨n,hn⟩
    have mem := carrier n p ((h.generic n).proper p hn).1
    exact ⟨mem,proper _ _ mem⟩
  · obtain ⟨p,gp⟩ := (h.generic 0).inhabited
    exact ⟨p,0,gp⟩
  · rintro p q ⟨n,gp⟩ hq pq
    have hp := ((h.generic n).proper p gp).1
    have incl := ((high.order p q).mp pq).2.2
    have qs := initial_weaken C (h.stage n) hp incl
    exact ⟨n,(h.generic n).upward p q gp qs (((h.stage n).order p q).mpr ⟨hp,qs,incl⟩)⟩
  · rintro p q ⟨i,gp⟩ ⟨j,gq⟩
    let n := max i j
    have a : i ≤ n := Nat.le_max_left i j
    have b : j ≤ n := Nat.le_max_right i j
    have hp := ((h.generic i).proper p gp).1
    have hq := ((h.generic j).proper q gq).1
    have gn := (h.agrees i n a p hp).mp gp
    have g'n := (h.agrees j n b q hq).mp gq
    obtain ⟨r,gr,rp,rq⟩ := (h.generic n).directed p q gn g'n
    have hr := carrier n r ((h.generic n).proper r gr).1
    exact ⟨r,⟨n,gr⟩,(high.order r p).mpr ⟨hr,carrier i p hp,(((h.stage n).order r p).mp rp).2.2⟩,
      (high.order r q).mpr ⟨hr,carrier j q hq,(((h.stage n).order r q).mp rq).2.2⟩⟩
  · rintro p ⟨i,gp⟩ D dense
    have hp := ((h.generic i).proper p gp).1
    have hpP := carrier i p hp
    obtainₛ D₀, hd₀ := ⟪q ∈ D | q ∈ P ∧ entry_sat_l(q,p,U)⟫
    obtain ⟨A,AD,anti,maximal⟩ := antichain_subset_l C osh D₀
    obtain ⟨all,_,cc⟩ := Levy.bounds C hw high wd rank
    have Aδ := lcoll_small_sub_v_eta_l C hw wdω reg rank
      (fun q hq => all q (anti.1 q hq).1) (cc A anti)
    obtain ⟨β,W,bδ,rW,AW⟩ := (ZF.v_unfold_l I Z rank A).mp Aδ
    obtain ⟨j,bj⟩ := h.cofinal β bδ
    let n := max i j
    have il : i ≤ n := Nat.le_max_left i j
    have jl : j ≤ n := Nat.le_max_right i j
    have βn : M.MemberSubset β (h.height n) :=
      (h.ordinal n).transitive _ (h.monotone j n jl β bj)
    have small (a : M.Domain) (aA : M.mem a A) : M.mem a (h.carrier n) :=
      initial_at_rank C (h.stage n) high od (h.ordinal n) βn rW (anti.1 a aA).1
        (AW a aA)
    obtain ⟨F,emb,edge⟩ := initial_embedding C (h.stage n) high (h.ordinal n) (lower n) hw
    let Pn := h.carrier n
    let Un := h.order n
    obtainₛ E, he := ⟪q ∈ Pn | ∃ a ∈ A, entry_sat_l(q,a,Un)⟫
    have pn := (h.agrees i n il p hp).mp gp
    have d : Dense_d M (h.carrier n) (h.order n) (h.carrier n) (fun q => M.mem q E) p := by
      intro q hq
      have qP := carrier n q hq.1
      have qp := (high.order q p).mpr ⟨qP,hpP,(((h.stage n).order q p).mp hq.2.2).2.2⟩
      obtain ⟨t,tq,tD⟩ := dense q ⟨qP,proper _ _ qP,qp⟩
      have tp := osh.trans t q p tq.1 qP hpP tq.2.2 qp
      obtain ⟨a,aA,s,st,sa⟩ := maximal t ((hd₀ t).mpr ⟨tD,tq.1,tp⟩) tq.1 tq.2.1
      have aq := small a aA
      have compat : Cmp_d M P U P q a :=
        ⟨s,⟨st.1,st.2.1,osh.trans s t q st.1 tq.1 qP st.2.2 tq.2.2⟩,sa⟩
      obtain ⟨r,rq,ra⟩ := (emb.compat q a q a ((edge q q).mpr ⟨hq.1,rfl⟩)
        ((edge a a).mpr ⟨aq,rfl⟩)).mp compat
      exact ⟨r,rq,(he r).mpr ⟨rq.1,a,aA,ra⟩⟩
    obtain ⟨q,gq,hq⟩ := (h.generic n).meets p pn E d
    obtain ⟨_,a,aA,qa⟩ := (he q).mp hq
    exact ⟨a,⟨n,(h.generic n).upward q a gq (small a aA) qa⟩,((hd₀ a).mp (AD a aA)).1⟩

omit low high in
/-- The union recovers each accepted stage exactly, not only forwards. -/
theorem CofinalInitials.restriction (h : CofinalInitials C w δ)
    (n : Nat) {p : M.Domain} (hp : M.mem p (h.carrier n)) :
    (∃ i, h.filter i p) ↔ h.filter n p := by
  constructor
  · rintro ⟨i,gi⟩
    let m := max i n
    have gm := (h.agrees i m (Nat.le_max_left i n) p ((h.generic i).proper p gi).1).mp gi
    exact (h.agrees n m (Nat.le_max_right i n) p hp).mpr gm
  · exact fun g => ⟨n,g⟩

#print axioms CofinalInitials.realize
#print axioms CofinalInitials.restriction


omit low in
/-- If the tower extension contains every accepted stage as a checked
subset, it contains all bounded cuts of the assembled filter. The
whole collapse generic need not be a set in the tower extension. -/
theorem CofinalInitials.keeps (h : CofinalInitials C w δ) (od : M.IsOrdinal δ)
    {E : Structure.{u}} (e : FullMap M E)
    (seen : ∀ n, ∃ s, ∀ p, E.mem (e.map p) s ↔ h.filter n p) :
    Keeps C δ (fun p => ∃ n, h.filter n p) e := by
  intro β W bδ rW
  obtain ⟨n,bn⟩ := h.cofinal β bδ
  obtain ⟨s,hs⟩ := seen n
  refine ⟨s,fun p pW => (hs p).trans ⟨fun gp => ⟨n,gp⟩,?_⟩⟩
  rintro ⟨m,gm⟩
  have pP := initial_carrier C (h.stage m) high (od.transitive _ (h.below m)) p
    ((h.generic m).proper p gm).1
  have pn := initial_at_rank C (h.stage n) high od (h.ordinal n)
    ((h.ordinal n).transitive β bn) rW pP pW
  exact (CofinalInitials.restriction C h n pn).mp ⟨m,gm⟩

#print axioms CofinalInitials.keeps


omit low high in
/-- A genuine bounded collapse generic over the original ground,
with no selected larger generic required. -/
structure InitialGeneric (w δ : M.Domain) where
  height : M.Domain
  coord : M.Domain
  carrier : M.Domain
  order : M.Domain
  levy : Levy Z w height coord carrier order
  ord : M.IsOrdinal height
  below : M.mem height δ
  filter : M.Domain → Prop
  generic : Generic_d M carrier order carrier filter

omit low high in
def InitialGeneric.Extends {s t : InitialGeneric C w δ} : Prop :=
  M.MemberSubset s.height t.height ∧
    ∀ p, M.mem p s.carrier → (s.filter p ↔ t.filter p)

omit low high in
theorem InitialGeneric.Extends.trans {s t u : InitialGeneric C w δ}
    (st : InitialGeneric.Extends C (s := s) (t := t))
    (tu : InitialGeneric.Extends C (s := t) (t := u)) :
    InitialGeneric.Extends C (s := s) (t := u) :=
  ⟨fun x hx => tu.1 x (st.1 x hx),
    fun p hp => (st.2 p hp).trans (tu.2 p (initial_carrier C s.levy t.levy st.1 p hp))⟩

omit low high in
/-- Countability is used outside the model. The extension step works
on the same accepted bounded generic, while the next requested ordinal
comes from the external enumeration of the original ground. -/
theorem CofinalInitials.of_extension (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (ready : InitialGeneric C w δ → Prop) (s₀ : InitialGeneric C w δ) (hs₀ : ready s₀)
    (next : ∀ s, ready s → ∀ β, M.mem β δ → ∃ t, ready t ∧ M.mem β t.height ∧
      InitialGeneric.Extends C (s := s) (t := t)) :
    ∃ h : CofinalInitials C w δ, ∀ n,
      ready ⟨h.height n,h.coords n,h.carrier n,h.order n,h.stage n,h.ordinal n,
        h.below n,h.filter n,h.generic n⟩ := by
  classical
  obtain ⟨enum,onto⟩ := count
  let cap (n : Nat) (s : InitialGeneric C w δ) :=
    if M.mem (enum n) δ then enum n else s.height
  have capδ (n : Nat) (s : InitialGeneric C w δ) : M.mem (cap n s) δ := by
    by_cases h : M.mem (enum n) δ
    · simpa only [cap, ite_eq_left h] using h
    · simpa only [cap, ite_eq_right h] using s.below
  let Stage := {s : InitialGeneric C w δ // ready s}
  let existsNext (n : Nat) (s : Stage) := next s.val s.property (cap n s.val) (capδ n s.val)
  let succ (n : Nat) (s : Stage) : Stage :=
    ⟨Classical.choose (existsNext n s),(Classical.choose_spec (existsNext n s)).1⟩
  let stages : Nat → Stage := Nat.rec ⟨s₀,hs₀⟩ succ
  let stageAt (n : Nat) : InitialGeneric C w δ := (stages n).val
  have step n : M.mem (cap n (stageAt n)) (stageAt (n+1)).height ∧
      InitialGeneric.Extends C (s := stageAt n) (t := stageAt (n+1)) :=
    (Classical.choose_spec (existsNext n (stages n))).2
  have mono i j (ij : i ≤ j) : InitialGeneric.Extends C (s := stageAt i) (t := stageAt j) := by
    induction ij with
    | refl => exact ⟨fun _ h => h,fun _ _ => Iff.rfl⟩
    | step ij ih => exact InitialGeneric.Extends.trans C ih (step _).2
  refine ⟨⟨fun n => (stageAt n).height,fun n => (stageAt n).coord,fun n => (stageAt n).carrier,
    fun n => (stageAt n).order,fun n => (stageAt n).levy,fun n => (stageAt n).ord,fun n => (stageAt n).below,
    ?_,fun i j le => (mono i j le).1,fun n => (stageAt n).filter,fun n => (stageAt n).generic,
    fun i j le => (mono i j le).2⟩,fun n => (stages n).property⟩
  intro β bδ
  obtain ⟨n,rfl⟩ := onto β
  exact ⟨n+1,by simpa only [cap,ite_eq_left bδ] using (step n).1⟩

#print axioms CofinalInitials.of_extension


omit low high C in
/-- A local absorption strategy that produces seen stages yields one
actual object-language Lévy collapse, and reads each bounded fragment
of its generic within the specified outer model. No tower comparison
or equality of real spaces is assumed. -/
theorem collapse_of_stage_extension (c : Context.{u}) (w₀ : Window c)
    {E : Structure.{u}} (e : FullMap c.M E)
    (ready : InitialGeneric c.C c.w c.δ → Prop) (s₀ : InitialGeneric c.C c.w c.δ)
    (hs₀ : ready s₀)
    (next : ∀ s, ready s → ∀ β, c.M.mem β c.δ → ∃ t, ready t ∧ c.M.mem β t.height ∧
      InitialGeneric.Extends c.C (s := s) (t := t))
    (seen : ∀ s, ready s → ∃ a, ∀ p, E.mem (e.map p) a ↔ s.filter p) :
    ∃ h : Collapse c, Keeps c.C c.δ h.H e := by
  obtain ⟨st,rs⟩ := CofinalInitials.of_extension c.C c.count ready s₀ hs₀ next
  obtain ⟨K,P,U,l⟩ := levy_exists (ZFC.models_zf_l c.C) c.w c.δ
  let H (p : c.M.Domain) := ∃ n, st.filter n p
  have g := st.realize c.C l c.omega c.woodin w₀.rank
  let h : Collapse c := ⟨K,P,U,l,H,g⟩
  exact ⟨h,st.keeps c.C l (v_ordinal_l (pairs c.C) w₀.rank) e (fun n => seen _ (rs n))⟩

#print axioms collapse_of_stage_extension

end UltimateL.Sealing.Levy
