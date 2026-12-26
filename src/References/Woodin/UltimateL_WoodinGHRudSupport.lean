import UltimateL_WoodinGHBinaryClosureSet
/-! Uniform support for the members of every primitive of the actual
YesMetaZFC `Rd_sym` menu. Pair preparation and a single fiber-family
preparation suffice; no arbitrary power set or choice of witnesses. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
variable {M : Structure.{0}} {T U B : M.Domain}
theorem gh_kpair_supported
    (pairs : ∀ x y, M.mem x U → M.mem y U → ∀ z, Pair_d M z x y → M.mem z U)
    {x y p : M.Domain} (hx : M.mem x U) (hy : M.mem y U) (kp : KPair_d M p x y) : M.mem p U := by
  obtain ⟨s,t,ss,tt,pp⟩ := kp
  apply pairs s t _ _ p pp
  · exact pairs x x hx hx s (fun z => (ss z).trans ⟨Or.inl, fun h => h.elim id id⟩)
  · exact pairs x y hx hy t tt

theorem gh_rud_values_have_support
    (tr : M.TransitiveSet T) (tu : M.MemberSubset T U)
    (pairs : ∀ x y, M.mem x U → M.mem y U → ∀ z, Pair_d M z x y → M.mem z U)
    (ub : M.MemberSubset U B)
    (fib : ∀ x y t, M.mem x T → M.mem y T → Rd_fiber_d x y t → M.mem t B)
    {a b c out : M.Domain} (ha : M.mem a T) (hb : M.mem b T) (hc : M.mem c T)
    {k : Rd_sym} (val : Rd_fun_d k a b c out) : M.MemberSubset out B := by
  have ent {x y F} (hF : M.mem F T) (e : Rd_entry_d x y F) := rd_entry_transitive_l tr hF e
  have kp {x y t} (xT : M.mem x T) (yT : M.mem y T) (p : KPair_d M t x y) :=
    gh_kpair_supported pairs (tu x xT) (tu y yT) p
  have tri {x y z t} (xT : M.mem x T) (yT : M.mem y T) (zT : M.mem z T) (p : Rd_triple_d t x y z) : M.mem t B := by
    obtain ⟨q,qp,tp⟩ := p
    exact ub _ (gh_kpair_supported pairs (tu _ xT) (kp yT zT qp) tp)
  have one {x s} (xu : M.mem x U) (ss : ∀ v, M.mem v s ↔ v=x) : M.mem s U :=
    pairs x x xu xu s (fun z => (ss z).trans ⟨Or.inl, fun h => h.elim id id⟩)
  intro t ht
  have h := (val t).mp ht
  cases k with
  | pair => exact ub t (tu t (h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)))
  | diff => exact ub _ (tu _ (tr a ha t h.1))
  | prod =>
    obtain ⟨x,y,hx,hy,p⟩ := h
    exact ub _ (kp (tr _ ha _ hx) (tr _ hb _ hy) p)
  | mid =>
    obtain ⟨x,y,z,hy,e,p⟩ := h
    exact tri (ent hb e).1 (tr _ ha _ hy) (ent hb e).2 p
  | last =>
    obtain ⟨x,y,z,hz,e,p⟩ := h
    exact tri (ent hb e).1 (ent hb e).2 (tr _ ha _ hz) p
  | union =>
    obtain ⟨x,hx,h⟩ := h
    exact ub _ (tu _ (tr x (tr _ ha _ hx) _ h))
  | range => obtain ⟨x,e⟩ := h; exact ub _ (tu _ (ent ha e).2)
  | mem => obtain ⟨x,y,hx,hy,_,p⟩ := h; exact ub _ (kp (tr _ ha _ hx) (tr _ ha _ hy) p)
  | fibers => obtain ⟨y,hy,p⟩ := h; exact fib a y t ha (tr _ hb _ hy) p
  | opair => exact ub _ (h.elim (one (tu a ha)) (pairs a b (tu _ ha) (tu _ hb) t))
  | triple =>
    rcases h with s | ⟨p,yp,tp⟩
    · exact ub _ (one (tu _ ha) s)
    · exact ub _ (pairs a p (tu _ ha) (kp hb hc yp) t tp)
  | adj => exact ub _ (h.elim (fun e => e ▸ tu a ha) (kp hb hc))
  | fiber => exact ub _ (tu _ (ent ha h).1)
#print axioms gh_rud_values_have_support
end UltimateL.Intro.RankMarker
