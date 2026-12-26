import UltimateL_WoodinHCPackedAnchor
import YesMetaZFC.SetTheory.Ord.Code.Enumeration

/-! Actual natural address bounds and omega tapes for the packed
chart atoms. A whole internally finite row prefix can be read in
one actual prefix; no host-finite list of addresses is required. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- All coordinates of an internally finite row prefix lie below a
single natural address. The diagonal chosen is strictly larger
than both row number and prefix length. -/
theorem gh_chart_row_addresses_bounded {w f g r n : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d I w f g)
    (rw : M.mem r w) (nw : M.mem n w) :
    ∃ D, M.mem D w ∧ ∀ k, M.mem k n → ∀ u,
      Rd_entry_d u r f → Rd_entry_d u k g → M.mem u D := by
  let ow := hw.isOrdinal K
  obtain ⟨m,mx⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow rw nw
  have mw := mx.mem rw nw
  obtain ⟨s,succ,sw⟩ := hw.1.2 m mw
  have rs := mx.left_mem_or_eq.elim
    (fun rm => (succ r).mpr (.inl rm)) (fun e => e.symm ▸ succ.predecessor_mem)
  have ns := mx.right_mem_or_eq.elim
    (fun nm => (succ n).mpr (.inl nm)) (fun e => e.symm ▸ succ.predecessor_mem)
  obtain ⟨D,diag⟩ := oc_pair_exists_l I Z (ow.mem sw) (ow.mem sw)
  refine ⟨D,oc_pair_natural_l I Z hw sw sw diag,fun k kn u ur uk => ?_⟩
  have q := (idx.read u r k).mp ⟨ur,uk⟩
  have ks := (ow.mem sw).transitive n ns k kn
  obtain ⟨l,lmax⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 (ow.mem sw) rs ks
  obtain ⟨x,hx⟩ := I.total r k
  obtain ⟨y,hy⟩ := I.total s s
  exact (oc_pair_order_l Z hx hy q.2.2 diag).mpr
    ⟨r,k,s,s,l,s,hx,hy,lmax,.inl ⟨rfl,.inl rfl⟩,.inl (lmax.mem rs ks)⟩

/-- Pack the actual family of row branches by the same natural
addresses as the chart. Its tape is one actual internal sequence. -/
theorem gh_chart_row_branch_tape {w f g Q W B : M.Domain}
    (idx : Kc_index_d I w f g)
    (space : M.IsFunctionSpace I W w Q)
    (array : M.IsSetFunctionFromTo I B w W) :
    ∃ t, M.IsSetFunctionFromTo I t w Q ∧ ∀ k v,
      Rd_entry_d k v t ↔ M.mem k w ∧ ∃ i j q,
        Rd_entry_d k i f ∧ Rd_entry_d k j g ∧ Rd_entry_d i q B ∧ Rd_entry_d j v q := by
  obtainₛ (point) t, tf, law := ⟪k ∈ w ↦ v ∈ Q | ∃ i j q,
    rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧ rd_entry0_sat_l(i,q,B) ∧
    rd_entry0_sat_l(j,v,q)⟫ using I
  case value =>
    intro k kw
    obtain ⟨i,iw,ki⟩ := idx.fst.2.1 k kw
    obtain ⟨j,jw,kj⟩ := idx.snd.2.1 k kw
    obtain ⟨q,qW,iq⟩ := array.2.2 i iw
    have qf := (space q).mp qW
    obtain ⟨v,vQ,jv⟩ := qf.2.2 j jw
    refine ⟨v,vQ,⟨i,j,q,ki,kj,iq,jv⟩,?_⟩
    rintro a ⟨i',j',q',ki',kj',iq',ja⟩
    have ei : i' = i := (fn0_function_l K idx.fst).1.2 k i' i ki' ki
    have ej : j' = j := (fn0_function_l K idx.snd).1.2 k j' j kj' kj
    subst i'; subst j'
    have eq : q' = q := array.1.2 i q' q iq' iq
    subst q'
    exact qf.1.2 j v a jv ja
  exact ⟨t,tf,law⟩

#print axioms gh_chart_row_addresses_bounded
#print axioms gh_chart_row_branch_tape

end UltimateL.Intro.RankMarker
