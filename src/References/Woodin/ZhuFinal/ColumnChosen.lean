import ColumnSound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Active / active_m (f g x r n) in M :=
  ⟪KP.succ0_sat_l(r,n) ∧ ∃ i k, rd_entry0_sat_l(n,i,f) ∧ rd_entry0_sat_l(n,k,g) ∧ rd_entry0_sat_l(i,k,x)⟫

set_predicate Wanted / wanted_m (w f g d e x c r h) in M :=
  ⟪((¬ ∃ n ∈ w, Active(f,g,x,r,n)) ∧ GhCodePair(w,f,g,c,e,h)) ∨
    ∃ n ∈ w, Active(f,g,x,r,n) ∧ ∃ a, GhPackedRow(w,f,g,d,n,a) ∧ GhCodePair(w,f,g,a,c,h)⟫

theorem pair_unique {w f g a b h t : M.Domain} (idx : Kc_index_d I w f g)
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (p : GhCodePair w f g a b h)
    (q : GhCodePair w f g a b t) : h = t := by
  apply p.1.ext_l Z.1 q.1; intro i iw
  obtain ⟨x,xw,ix⟩ := af.2.1 i iw
  obtain ⟨y,yw,iy⟩ := bf.2.1 i iw
  obtain ⟨u,uw,iu⟩ := p.1.2.1 i iw
  obtain ⟨v,vw,iv⟩ := q.1.2.1 i iw
  have up := (idx.read u x y).mp (p.2 i iw x xw y yw u uw ix iy iu)
  have vp := (idx.read v x y).mp (q.2 i iw x xw y yw v vw ix iy iv)
  obtain rfl := oc_pair_unique_l I Z up.2.2 vp.2.2
  exact ⟨u,iu,iv⟩

theorem wanted_unique {w f g d e x c r h h' : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d I w f g)
    (ef : Fn0_d w w e) (cf : Fn0_d w w c)
    (t : Wanted w f g d e x c r h) (t' : Wanted w f g d e x c r h') : h = h' := by
  rcases t with ⟨no,p⟩ | ⟨n,nw,act,a,ar,p⟩ <;>
    rcases t' with ⟨no',p'⟩ | ⟨n',nw',act',a',ar',p'⟩
  · exact pair_unique Z idx cf ef p p'
  · exact (no ⟨n',nw',act'⟩).elim
  · exact (no' ⟨n,nw,act⟩).elim
  · obtain rfl := act.1.predecessor_eq Z.1 ((hw.isOrdinal K).mem nw) act'.1
    obtain rfl := gh_packed_row_unique Z ar ar'
    exact pair_unique Z idx ar.1 cf p p'

theorem chosen_array {w R η Q F T f g d e x c P B : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g) (oη : M.IsOrdinal η)
    (pQ : M.IsCartesianProduct I Q w η) (fs : Fseq_space_d I w Q F)
    (er : M.mem e R) (cr : M.mem c R)
    (orig : ∀ y, Fn0_d w w y → (Tp_projection_d I w w Q F T y ↔ M.mem y B))
    (edge : ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B))
    (ce : Rd_entry_d c e P)
    (reqs : ∀ n, M.mem n w → ∀ i k, Rd_entry_d n i f → Rd_entry_d n k g →
      Rd_entry_d i k x → ∃ a, GhPackedRow w f g d n a ∧ Rd_entry_d a c P) :
    ∃ W L, M.IsFunctionSpace I W w Q ∧ M.IsSetFunctionFromTo I L w W ∧ ∀ r b, Rd_entry_d r b L ↔
       M.mem r w ∧ ∃ h, Wanted w f g d e x c r h ∧ GhChartLeftmost Z w Q F T h b := by
  have ef := fn0_of_function_l K ((real.2 e).mp er)
  have cf := fn0_of_function_l K ((real.2 c).mp cr)
  have total (r : M.Domain) : ∃ h, Wanted w f g d e x c r h ∧
      Tp_projection_d I w w Q F T h := by
    by_cases hit : ∃ n, M.mem n w ∧ Active f g x r n
    · obtain ⟨n,nw,rn,i,k,ni,nk,ik⟩ := hit
      obtain ⟨a,ar,ac⟩ := reqs n nw i k ni nk ik
      obtain ⟨h,p,hB⟩ := (edge a c ((real.2 a).mpr (fn0_function_l K ar.1)) cr).mp ac
      exact ⟨h,.inr ⟨n,nw,⟨rn,i,k,ni,nk,ik⟩,a,ar,p⟩,(orig h p.1).mpr hB⟩
    · obtain ⟨h,p,hB⟩ := (edge c e cr er).mp ce
      exact ⟨h,.inl ⟨hit,p⟩,(orig h p.1).mpr hB⟩
  obtain ⟨W,ws⟩ := ZF.exists_functionSpace Z I w Q
  obtainₛ (point) L,lf,law := ⟪r ∈ w ↦ b ∈ W | ∃ h,
    Wanted(w,f,g,d,e,x,c,r,h) ∧ GhChartLeftmost(w,Q,F,T,h,b)⟫ using I
  case value =>
    intro r _
    obtain ⟨h,want,hit⟩ := total r
    obtain ⟨b,least⟩ := gh_chart_leftmost_exists Z real.1 oη pQ fs hit
    refine ⟨b,(ws b).mpr least.1.1,⟨h,want,least⟩,?_⟩
    rintro b' ⟨h',want',least'⟩
    obtain rfl := wanted_unique Z real.1 idx ef cf want want'
    exact gh_chart_leftmost_unique Z real.1 oη pQ least least'
  exact ⟨W,L,ws,lf,law⟩

#print axioms chosen_array
end UltimateL.RouteCol
