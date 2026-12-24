import RouteBSignedTagged
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealRelation
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons

namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory Descriptive InnerModel Pmax Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w R f g z b i a p c l r k h x y : M.Domain}

/-- Literal coordinate pairing, definitionally the same predicate as
GhCodePair in UltimateL_WoodinHCNameQuery. No recoding of f,g. -/
set_predicate OriginalPair / rbOriginalPair_m (w f g x y c) in M :=
  ⟪Fn0_d(w,w,c) ∧ ∀ i ∈ w, ∀ a ∈ w, ∀ b ∈ w, ∀ z ∈ w,
    rd_entry0_sat_l(i,a,x) → rd_entry0_sat_l(i,b,y) → rd_entry0_sat_l(i,z,c) →
      (rd_entry0_sat_l(z,a,f) ∧ rd_entry0_sat_l(z,b,g))⟫

/-- A first-digit clopen namespace. Explicit names use a right
coordinate b, every other name is the literal stage-zero default. -/
set_predicate AnchorRoute / anchorRoute_m (w f g z b i a p) in M using Z, Z.1, I :=
  ⟪Fn0_d(w,w,a) ∧ Fn0_d(w,w,p) ∧ i ∈ w ∧ ∃ k l r,
    rd_entry0_sat_l(z,k,a) ∧ rd_entry0_sat_l(k,l,f) ∧ rd_entry0_sat_l(k,r,g) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(r,b) ∧ Formula.satisfies_extensionalEq_iff_eq(i,l) ∧
      cons_sat_l(z,k,p,a)) ∨
     (¬ Formula.satisfies_extensionalEq_iff_eq(r,b) ∧ Formula.satisfies_extensionalEq_iff_eq(i,z) ∧
       Formula.satisfies_extensionalEq_iff_eq(p,a)))⟫

theorem fresh_anchor_tag (hw : M.IsOmega w) (zw : M.mem z w) (idx : Kc_index_d I w f g) :
    ∃ b, M.mem b w ∧ ∀ d, Rd_entry_d z d f → d ≠ b := by
  obtain ⟨d,dw,zd⟩ := idx.fst.2.1 z zw
  obtain ⟨b,sb,bw⟩ := hw.1.2 d dw
  exact ⟨b,bw,fun e ze => by
    obtain rfl := (fn0_function_l K idx.fst).1.2 z d e zd ze
    intro eq
    exact KP.mem_irrefl_d K d (eq.symm ▸ sb.predecessor_mem)⟩

private theorem tail_unique (hw : M.IsOmega w) (zero : ∀ h, ¬ M.mem h z)
    {p q h : M.Domain} (pf : Fn0_d w w p) (qf : Fn0_d w w q)
    (af : Fn0_d w w a) (u : Cons_d I z k p a) (v : Cons_d I z h q a) :
    k = h ∧ p = q := by
  have zk : M.PairMember I z k a := (u.2 z k).mpr (.inl ⟨rfl,rfl⟩)
  have zh : M.PairMember I z h a := (v.2 z h).mpr (.inl ⟨rfl,rfl⟩)
  refine ⟨(fn0_function_l K af).1.2 z k h zk zh,?_⟩
  apply pf.ext_l Z.1 qf
  intro j jw
  obtain ⟨t,_,jt⟩ := pf.2.1 j jw
  obtain ⟨m,sm,mw⟩ := hw.1.2 j jw
  have mt := (Cons_d.successor_l I Z hw zero jw sm u).mpr jt
  exact ⟨t,jt,(Cons_d.successor_l I Z hw zero jw sm v).mp mt⟩

theorem anchor_route_total (hw : M.IsOmega w) (zero : ∀ h, ¬ M.mem h z)
    (zw : M.mem z w) (idx : Kc_index_d I w f g) (af : Fn0_d w w a) :
    ∃ i p, AnchorRoute Z w f g z b i a p := by
  obtain ⟨k,kw,zk⟩ := af.2.1 z zw
  obtain ⟨l,lw,kl⟩ := idx.fst.2.1 k kw
  obtain ⟨r,rw,kr⟩ := idx.snd.2.1 k kw
  by_cases eq : r=b
  · obtain ⟨h,p,_,pf,con⟩ := tail_omega_l I Z hw zero (fn0_function_l K af)
    have zh : M.PairMember I z h a := (con.2 z h).mpr (.inl ⟨rfl,rfl⟩)
    obtain rfl := (fn0_function_l K af).1.2 z k h zk zh
    exact ⟨l,p,af,fn0_of_function_l K pf,lw,k,l,r,zk,kl,kr,.inl ⟨eq,rfl,con⟩⟩
  · exact ⟨z,a,af,af,zw,k,l,r,zk,kl,kr,.inr ⟨eq,rfl,rfl⟩⟩

theorem anchor_route_unique (hw : M.IsOmega w) (zero : ∀ h, ¬ M.mem h z)
    (idx : Kc_index_d I w f g) {i' p' : M.Domain}
    (u : AnchorRoute Z w f g z b i a p) (v : AnchorRoute Z w f g z b i' a p') :
    i = i' ∧ p = p' := by
  obtain ⟨af,pf,iw,k,l,r,zk,kl,kr,u⟩ := u
  obtain ⟨_,qf,_,k',l',r',zk',kl',kr',v⟩ := v
  obtain rfl := (fn0_function_l K af).1.2 z k k' zk zk'
  obtain rfl := (fn0_function_l K idx.fst).1.2 k l l' kl kl'
  obtain rfl := (fn0_function_l K idx.snd).1.2 k r r' kr kr'
  rcases u with ⟨rb,il,con⟩|⟨rb,iz,pa⟩ <;> rcases v with ⟨rb',il',con'⟩|⟨rb',iz',pa'⟩
  · exact ⟨il.trans il'.symm,(tail_unique Z hw zero pf qf af con con').2⟩
  · exact (rb' rb).elim
  · exact (rb rb').elim
  · exact ⟨iz.trans iz'.symm,pa.trans pa'.symm⟩

theorem anchor_route_onto (hw : M.IsOmega w) (zero : ∀ h, ¬ M.mem h z)
    (_zw : M.mem z w) (bw : M.mem b w) (idx : Kc_index_d I w f g)
    (iw : M.mem i w) (pf : Fn0_d w w p) :
    ∃ a, AnchorRoute Z w f g z b i a p := by
  obtain ⟨k,ikb⟩ := oc_pair_exists_l I Z ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem bw)
  obtain ⟨ki,kb⟩ := (idx.read k i b).mpr ⟨iw,bw,ikb⟩
  have kw := (idx.fst.bound_l ki).1
  obtain ⟨a,af,con⟩ := cons_omega_l I Z hw zero kw (fn0_function_l K pf)
  have zk : M.PairMember I z k a := (con.2 z k).mpr (.inl ⟨rfl,rfl⟩)
  exact ⟨a,fn0_of_function_l K af,pf,iw,k,i,b,zk,ki,kb,.inl ⟨rfl,rfl,con⟩⟩

/-- Every original literal real anchor a = pair(x,f) remains exactly
the old name a in the zero chart, for all x, not just the target x. -/
theorem anchor_route_literal (zw : M.mem z w) (idx : Kc_index_d I w f g)
    (fresh : ∀ d, Rd_entry_d z d f → d ≠ b) (xf : Fn0_d w w x)
    (pair : OriginalPair w f g x f a) :
    AnchorRoute Z w f g z b z a a := by
  obtain ⟨u,uw,zu⟩ := xf.2.1 z zw
  obtain ⟨d,dw,zd⟩ := idx.fst.2.1 z zw
  obtain ⟨k,kw,zk⟩ := pair.1.2.1 z zw
  obtain ⟨ku,kd⟩ := pair.2 z zw u uw d dw k kw zu zd zk
  exact ⟨pair.1,pair.1,zw,k,u,d,zk,ku,kd,.inr ⟨fresh d zd,rfl,rfl⟩⟩

/-- The stage and explicit/default bit are determined by the initial
digit. The name value p need not be constant on its clopen cell. -/
theorem anchor_route_same_tag (idx : Kc_index_d I w f g)
    {a' i' p' : M.Domain} (u : AnchorRoute Z w f g z b i a p)
    (v : AnchorRoute Z w f g z b i' a' p')
    (same : ∀ k, Rd_entry_d z k a → Rd_entry_d z k a') :
    i = i' ∧ ((∃ k, Rd_entry_d z k a ∧ Rd_entry_d k b g) ↔
      ∃ k, Rd_entry_d z k a' ∧ Rd_entry_d k b g) := by
  obtain ⟨af,_,_,k,l,r,zk,kl,kr,u⟩ := u
  obtain ⟨ag,_,_,k',l',r',zk',kl',kr',v⟩ := v
  obtain rfl := (fn0_function_l K ag).1.2 z k k' (same k zk) zk'
  obtain rfl := (fn0_function_l K idx.fst).1.2 k l l' kl kl'
  obtain rfl := (fn0_function_l K idx.snd).1.2 k r r' kr kr'
  refine ⟨?_,?_⟩
  · rcases u with ⟨rb,il,con⟩|⟨rb,iz,pa⟩ <;> rcases v with ⟨rb',il',con'⟩|⟨rb',iz',pa'⟩
    · exact il.trans il'.symm
    · exact (rb' rb).elim
    · exact (rb rb').elim
    · exact iz.trans iz'.symm
  · constructor
    · rintro ⟨h,zh,hb⟩
      obtain rfl := (fn0_function_l K af).1.2 z k h zk zh
      exact ⟨k,zk',hb⟩
    · rintro ⟨h,zh,hb⟩
      obtain rfl := (fn0_function_l K ag).1.2 z k h zk' zh
      exact ⟨k,zk,hb⟩

/-- For the *original* coordinate pair relation, one initial digit
of the edge code determines both chart numbers. -/
theorem paired_routes_same_tags (zw : M.mem z w) (idx : Kc_index_d I w f g)
    {a' y' c' i' j j' t t' p' : M.Domain}
    (ab : OriginalPair w f g a y c) (ab' : OriginalPair w f g a' y' c')
    (au : AnchorRoute Z w f g z b i a p) (au' : AnchorRoute Z w f g z b i' a' p')
    (bu : AnchorRoute Z w f g z b j y t) (bu' : AnchorRoute Z w f g z b j' y' t')
    (same : ∀ k, Rd_entry_d z k c → Rd_entry_d z k c') :
    i = i' ∧ j = j' := by
  obtain ⟨e,ew,ze⟩ := ab.1.2.1 z zw
  obtain ⟨a₀,aw,za⟩ := au.1.2.1 z zw
  obtain ⟨b₀,bw,zb⟩ := bu.1.2.1 z zw
  obtain ⟨a₁,aw',za'⟩ := au'.1.2.1 z zw
  obtain ⟨b₁,bw',zb'⟩ := bu'.1.2.1 z zw
  obtain ⟨ea,eb⟩ := ab.2 z zw a₀ aw b₀ bw e ew za zb ze
  obtain ⟨ea',eb'⟩ := ab'.2 z zw a₁ aw' b₁ bw' e ew za' zb' (same e ze)
  obtain rfl := (fn0_function_l K idx.fst).1.2 e a₀ a₁ ea ea'
  obtain rfl := (fn0_function_l K idx.snd).1.2 e b₀ b₁ eb eb'
  exact ⟨(anchor_route_same_tag Z idx au au' (fun k zk =>
      (fn0_function_l K au.1).1.2 z a₀ k za zk ▸ za')).1,
    (anchor_route_same_tag Z idx bu bu' (fun k zk =>
      (fn0_function_l K bu.1).1.2 z b₀ k zb zk ▸ zb')).1⟩

#print axioms fresh_anchor_tag
#print axioms anchor_route_total
#print axioms anchor_route_unique
#print axioms anchor_route_onto
#print axioms anchor_route_literal
#print axioms anchor_route_same_tag
#print axioms paired_routes_same_tags
end UltimateL.HODSeat.RouteB

