import RouteBAnchorNames

namespace UltimateL.HODSeat.RouteB
open YesMetaZFC.SetTheory Descriptive InnerModel Pmax Definitional.Project
open YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w R f g z b i a p c l r k h x y : M.Domain}

theorem original_pair_split (idx : Kc_index_d I w f g) (cf : Fn0_d w w c) :
    ∃ a b, Fn0_d w w a ∧ Fn0_d w w b ∧ OriginalPair w f g a b c := by
  obtainₛ (point) a,af,ar := ⟪i ∈ w ↦ u ∈ w | ∃ k, rd_entry0_sat_l(i,k,c) ∧ rd_entry0_sat_l(k,u,f)⟫ using I
  case value =>
    intro i iw
    obtain ⟨k,kw,ik⟩ := cf.2.1 i iw
    obtain ⟨u,uw,ku⟩ := idx.fst.2.1 k kw
    refine ⟨u,uw,⟨k,ik,ku⟩,?_⟩
    rintro v ⟨j,ij,jv⟩
    obtain rfl := (fn0_function_l K cf).1.2 i k j ik ij
    exact (fn0_function_l K idx.fst).1.2 k u v ku jv
  obtainₛ (point) b,bf,br := ⟪i ∈ w ↦ v ∈ w | ∃ k, rd_entry0_sat_l(i,k,c) ∧ rd_entry0_sat_l(k,v,g)⟫ using I
  case value =>
    intro i iw
    obtain ⟨k,kw,ik⟩ := cf.2.1 i iw
    obtain ⟨v,vw,kv⟩ := idx.snd.2.1 k kw
    refine ⟨v,vw,⟨k,ik,kv⟩,?_⟩
    rintro u ⟨j,ij,ju⟩
    obtain rfl := (fn0_function_l K cf).1.2 i k j ik ij
    exact (fn0_function_l K idx.snd).1.2 k v u kv ju
  refine ⟨a,b,fn0_of_function_l K af,fn0_of_function_l K bf,cf,?_⟩
  intro i iw u uw v vw k kw iu iv ik
  obtain ⟨_,j,ij,ju⟩ := (ar i u).mp iu
  obtain rfl := (fn0_function_l K cf).1.2 i k j ik ij
  obtain ⟨_,j,ij,jv⟩ := (br i v).mp iv
  obtain rfl := (fn0_function_l K cf).1.2 i k j ik ij
  exact ⟨ju,jv⟩

theorem original_pair_injective (idx : Kc_index_d I w f g)
    {a' b' : M.Domain} (af : Fn0_d w w a) (bf : Fn0_d w w b)
    (af' : Fn0_d w w a') (bf' : Fn0_d w w b')
    (ab : OriginalPair w f g a b c) (ab' : OriginalPair w f g a' b' c) :
    a=a' ∧ b=b' := by
  constructor
  · apply af.ext_l Z.1 af'
    intro i iw
    obtain ⟨u,uw,iu⟩ := af.2.1 i iw
    obtain ⟨v,vw,iv⟩ := bf.2.1 i iw
    obtain ⟨u',uw',iu'⟩ := af'.2.1 i iw
    obtain ⟨v',vw',iv'⟩ := bf'.2.1 i iw
    obtain ⟨k,kw,ik⟩ := ab.1.2.1 i iw
    have eq := (fn0_function_l K idx.fst).1.2 k u u'
      (ab.2 i iw u uw v vw k kw iu iv ik).1
      (ab'.2 i iw u' uw' v' vw' k kw iu' iv' ik).1
    exact ⟨u,iu,eq.symm ▸ iu'⟩
  · apply bf.ext_l Z.1 bf'
    intro i iw
    obtain ⟨u,uw,iu⟩ := af.2.1 i iw
    obtain ⟨v,vw,iv⟩ := bf.2.1 i iw
    obtain ⟨u',uw',iu'⟩ := af'.2.1 i iw
    obtain ⟨v',vw',iv'⟩ := bf'.2.1 i iw
    obtain ⟨k,kw,ik⟩ := ab.1.2.1 i iw
    have eq := (fn0_function_l K idx.snd).1.2 k v v'
      (ab.2 i iw u uw v vw k kw iu iv ik).2
      (ab'.2 i iw u' uw' v' vw' k kw iu' iv' ik).2
    exact ⟨v,iv,eq.symm ▸ iv'⟩

variable {L V U F W E N : M.Domain}

set_predicate RouteValue / routeValue_m (w f g z b L a y) in M using Z, Z.1, I :=
  ⟪∃ i p F, AnchorRoute(w,f,g,z,b,i,a,p) ∧ rd_entry0_sat_l(i,F,L) ∧ rd_entry0_sat_l(p,y,F)⟫

set_predicate RouteEdgeRow / routeEdgeRow_m (w R f g z b L k c) in M using Z, Z.1, I :=
  ⟪rd_entry0_sat_l(z,k,c) ∧ ∃ a ∈ R, ∃ a' ∈ R, OriginalPair(w,f,g,a,a',c) ∧
    ∃ y y', RouteValue(w,f,g,z,b,L,a,y) ∧ RouteValue(w,f,g,z,b,L,a',y') ∧ y ∈ y'⟫

/-- Given actual stage maps whose images cover U, the one clopen
routing map is a genuine internal surjection onto that same U.
The anchor property is preserved verbatim. -/
theorem assemble_anchor_map (real : Baire_d I w R) (hw : M.IsOmega w)
    (zero : ∀ h, ¬ M.mem h z) (zw : M.mem z w) (bw : M.mem b w)
    (idx : Kc_index_d I w f g) (fresh : ∀ d, Rd_entry_d z d f → d ≠ b)
    (lf : M.IsSetFunctionFromTo I L w V)
    (maps : ∀ H, M.mem H V → M.IsSetFunctionFromTo I H R U)
    (cover : ∀ y, M.mem y U → ∃ i, M.mem i w ∧ ∃ H, Rd_entry_d i H L ∧
      ∃ p, M.mem p R ∧ Rd_entry_d p y H)
    (zeroF : Rd_entry_d z F L)
    (anchors : ∀ x a, M.mem x R → OriginalPair w f g x f a → Rd_entry_d a x F) :
    ∃ N, M.IsSetFunctionFromTo I N R U ∧ M.IsSetSurjectiveOnto I N R U ∧
      (∀ a y, Rd_entry_d a y N ↔ M.mem a R ∧ RouteValue Z w f g z b L a y) ∧
      ∀ x a, M.mem x R → OriginalPair w f g x f a → Rd_entry_d a x N := by
  have route_bound i p a y H (r : AnchorRoute Z w f g z b i a p)
      (ih : Rd_entry_d i H L) (py : Rd_entry_d p y H) : M.mem y U :=
    (maps H (lf.output_mem_of_pairMember ih)).output_mem_of_pairMember py
  have total a (ar : M.mem a R) : ∃ y, M.mem y U ∧ RouteValue Z w f g z b L a y := by
    obtain ⟨i,p,route⟩ := anchor_route_total Z hw zero zw idx (fn0_of_function_l K ((real.2 a).mp ar))
    obtain ⟨H,hv,ih⟩ := lf.2.2 i route.2.2.1
    have pr := (real.2 p).mpr (fn0_function_l K route.2.1)
    obtain ⟨y,yu,py⟩ := (maps H hv).2.2 p pr
    exact ⟨y,yu,i,p,H,route,ih,py⟩
  obtainₛ (point) N,nf,nread := ⟪a ∈ R ↦ y ∈ U | RouteValue(w,f,g,z,b,L,a,y)⟫ using I
  case bound =>
    rintro a y _ ⟨i,p,H,route,ih,py⟩
    exact route_bound i p a y H route ih py
  case unique =>
    rintro a _ y y' ⟨i,p,H,route,ih,py⟩ ⟨j,q,G,route',jg,qy⟩
    obtain ⟨rfl,rfl⟩ := anchor_route_unique Z hw zero idx route route'
    obtain rfl := lf.1.2 i H G ih jg
    exact (maps H (lf.output_mem_of_pairMember ih)).1.2 p y y' py qy
  refine ⟨N,nf,?_,nread,?_⟩
  · intro y yu
    obtain ⟨i,iw,H,ih,p,pr,py⟩ := cover y yu
    obtain ⟨a,route⟩ := anchor_route_onto Z hw zero zw bw idx iw (fn0_of_function_l K ((real.2 p).mp pr))
    have ar := (real.2 a).mpr (fn0_function_l K route.1)
    exact ⟨a,ar,(nread a y).mpr ⟨ar,i,p,H,route,ih,py⟩⟩
  · intro x a xr pair
    have ar := (real.2 a).mpr (fn0_function_l K pair.1)
    exact (nread a x).mpr ⟨ar,z,a,F,anchor_route_literal Z zw idx fresh
      (fn0_of_function_l K ((real.2 x).mp xr)) pair,zeroF,anchors x a xr pair⟩

/-- The row table exists in N independently of its eventual low
complexity. A single edge code digit determines its row. -/
theorem route_edge_table_exists (_real : Baire_d I w R) :
    ∃ W, ∀ k c, Rd_entry_d k c W ↔ M.mem k w ∧ M.mem c R ∧
      RouteEdgeRow Z w R f g z b L k c := by
  obtainₛ D,un := ⟪w ∪ R⟫
  obtainₛ W,_rel,read := ⟪k,c ∈ D | k ∈ w ∧ c ∈ R ∧ RouteEdgeRow(w,R,f,g,z,b,L,k,c)⟫ using I
  exact ⟨W,fun k c => (read k c).trans ⟨fun r => r.2.2,
    fun ⟨kw,cr,h⟩ => ⟨(un k).mpr (.inl kw),(un c).mpr (.inr cr),kw,cr,h⟩⟩⟩

/-- If the actual local edge rows each get two ordinary trees, the
assembled graph is literally the membership graph of the map N.
No new marker, carrier, decoder or parameter is substituted. -/
theorem assembled_signed_edges (hw : M.IsOmega w) (zw : M.mem z w)
    (real : Baire_d I w R) (dc : Dc_d I w) (idx : Kc_index_d I w f g)
    (nf : M.IsSetFunctionFromTo I N R U)
    (values : ∀ a y, Rd_entry_d a y N ↔ M.mem a R ∧ RouteValue Z w f g z b L a y)
    (table : ∀ k c, Rd_entry_d k c W ↔ M.mem k w ∧ M.mem c R ∧ RouteEdgeRow Z w R f g z b L k c)
    (each : ∀ i, M.mem i w → ∃ P, SignedOn Z w R W i P) :
    ∃ P Q H T U' E, M.IsOrdinal P ∧ M.IsCartesianProduct I Q w P ∧
      Fseq_space_d I w Q H ∧ Tree_d H T ∧ Tree_d H U' ∧ M.MemberSubset E R ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q H T x ↔ M.mem x E)) ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Q H U' x ↔ ¬ M.mem x E)) ∧
      ∀ a a' c y y', OriginalPair w f g a a' c → Rd_entry_d a y N → Rd_entry_d a' y' N →
        (M.mem c E ↔ M.mem y y') := by
  obtain ⟨P,Q,H,T,U',E,op,prod,space,tt,uu,er,read,yes,no⟩ := signed_tagged_projection Z hw zw real dc each
  refine ⟨P,Q,H,T,U',E,op,prod,space,tt,uu,er,yes,no,?_⟩
  intro a a' c y y' pair ay by'
  have ar := nf.input_mem_of_pairMember ay
  have br := nf.input_mem_of_pairMember by'
  have cr := (real.2 c).mpr (fn0_function_l K pair.1)
  have af := fn0_of_function_l K ((real.2 a).mp ar)
  have bf := fn0_of_function_l K ((real.2 a').mp br)
  obtain ⟨k,kw,zk⟩ := pair.1.2.1 z zw
  constructor
  · intro ce
    obtain ⟨_,j,jw,zj,jc⟩ := (read c).mp ce
    obtain ⟨_,_,_,d,dr,d',dr',pair',v,v',rv,rv',vv'⟩ := (table j c).mp jc
    obtain ⟨rfl,rfl⟩ := original_pair_injective Z idx af bf
      (fn0_of_function_l K ((real.2 d).mp dr)) (fn0_of_function_l K ((real.2 d').mp dr')) pair pair'
    obtain rfl := nf.1.2 a y v ay ((values a v).mpr ⟨ar,rv⟩)
    obtain rfl := nf.1.2 a' y' v' by' ((values a' v').mpr ⟨br,rv'⟩)
    exact vv'
  · intro yy
    exact (read c).mpr ⟨cr,k,kw,zk,(table k c).mpr ⟨kw,cr,zk,a,ar,a',br,pair,y,y',
      ((values a y).mp ay).2,((values a' y').mp by').2,yy⟩⟩

#print axioms original_pair_split
#print axioms original_pair_injective
#print axioms assemble_anchor_map
#print axioms route_edge_table_exists
#print axioms assembled_signed_edges
end UltimateL.HODSeat.RouteB

