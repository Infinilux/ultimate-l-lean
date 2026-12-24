import UltimateL_WoodinGHDiagonalCandidates

/-! The actual set of local legal states and the actual arena edge set.
The alphabet Y need not be countable here. Finiteness of the partial
injection is always internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSlicePosition / ghSlicePosition_m (w X Y G L d s) in M using J :=
  ⟪∃ n ∈ w, ∃ h, kpair0_sat_l(s,n,h) ∧ finite_sat_l(w,h) ∧
    (∀ p ∈ h, ∃ x ∈ Y, ∃ a ∈ X, kpair0_sat_l(p,x,a)) ∧
    (∀ x a b, rd_entry0_sat_l(x,a,h) → rd_entry0_sat_l(x,b,h) → Formula.satisfies_extensionalEq_iff_eq(a,b)) ∧
    (∀ x y a, rd_entry0_sat_l(x,a,h) → rd_entry0_sat_l(y,a,h) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ k ∈ n, ∀ x y a b, rd_entry0_sat_l(x,a,h) → rd_entry0_sat_l(y,b,h) →
      (GhSliceGlobalRel(G,k,a,b) ↔ GhSliceLocalRel(L,d,k,x,y))⟫

set_predicate GhSliceArenaPositions / ghSliceArenaPositions_m (w X Y G L d W) in M using Z :=
  ⟪∀ s, s ∈ W ↔ GhSlicePosition(w,X,Y,G,L,d,s)⟫

set_predicate GhSliceArenaEdges / ghSliceArenaEdges_m (w Ar Ops W Y E) in M :=
  ⟪∀ p, p ∈ E ↔ ∃ s ∈ W, ∃ a ∈ Y, ∃ t ∈ W, ∃ r, kpair0_sat_l(p,r,t) ∧
    kpair0_sat_l(r,s,a) ∧ GhSliceDeadlineEdge(w,Ar,Ops,s,a,t)⟫

theorem gh_slice_position_intro {w X Y G L d s n h : M.Domain}
    (nw : M.mem n w) (pair : KPair_d M s n h) (fin : Finite_d J w h)
    (ok : GhFiniteDiagonalReply Z n X Y G L d h) :
    GhSlicePosition Z w X Y G L d s := by
  refine ⟨n,nw,h,pair,fin,?_,ok.function.2,ok.injective,ok.atomic⟩
  intro p ph
  obtain ⟨x,a,pr⟩ := ok.function.1 p ph
  obtain ⟨xy,ax⟩ := ok.domain x a ⟨p,pr,ph⟩
  exact ⟨x,xy,a,ax,pr⟩

include Z in
theorem gh_slice_arena_positions_exists (w X Y G L d : M.Domain) :
    ∃ W, GhSliceArenaPositions Z w X Y G L d W := by
  obtainₛ P,pp := ⟪Y × X⟫ using J
  obtainₛ B,pow := ⟪𝒫(P)⟫
  obtainₛ V,vp := ⟪w × B⟫ using J
  obtainₛ W,read := ⟪s ∈ V | GhSlicePosition(w,X,Y,G,L,d,s)⟫
  refine ⟨W,fun s => (read s).trans ⟨And.right,?_⟩⟩
  intro pos
  have ok := pos
  obtain ⟨n,nw,h,pr,_,sub,_⟩ := ok
  have hp : M.MemberSubset h P := fun p ph => (pp p).mpr (sub p ph)
  exact ⟨(vp s).mpr ⟨n,nw,h,(pow h).mpr hp,pr⟩,pos⟩

include Z in
theorem gh_slice_arena_edges_exists (w Ar Ops W Y : M.Domain) :
    ∃ E, GhSliceArenaEdges (M:=M) w Ar Ops W Y E := by
  obtainₛ P,pp := ⟪W × Y⟫ using J
  obtainₛ V,vp := ⟪P × W⟫ using J
  obtainₛ E,read := ⟪p ∈ V | ∃ s ∈ W, ∃ a ∈ Y, ∃ t ∈ W, ∃ r,
    kpair0_sat_l(p,r,t) ∧ kpair0_sat_l(r,s,a) ∧ GhSliceDeadlineEdge(w,Ar,Ops,s,a,t)⟫
  refine ⟨E,fun p => (read p).trans ⟨And.right,?_⟩⟩
  rintro ⟨s,sw,a,ay,t,tw,r,pr,rs,edge⟩
  exact ⟨(vp p).mpr ⟨r,(pp r).mpr ⟨s,sw,a,ay,rs⟩,t,tw,pr⟩,s,sw,a,ay,t,tw,r,pr,rs,edge⟩

include Z in
theorem gh_slice_arena_edge_iff {w Ar Ops W Y E s a t : M.Domain}
    (edges : GhSliceArenaEdges (M:=M) w Ar Ops W Y E) :
    GhSafetyEdge (M:=M) E s a t ↔ M.mem s W ∧ M.mem a Y ∧ M.mem t W ∧
      GhSliceDeadlineEdge (M:=M) w Ar Ops s a t := by
  constructor
  · rintro ⟨r,rs,p,pr,pe⟩
    obtain ⟨s',sw,a',ay,t',tw,r',pr',rs',edge⟩ := (edges p).mp pe
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    obtain ⟨rfl,rfl⟩ := J.injective rs rs'
    exact ⟨sw,ay,tw,edge⟩
  · rintro ⟨sw,ay,tw,edge⟩
    obtain ⟨r,rs⟩ := J.total s a
    obtain ⟨p,pr⟩ := J.total r t
    exact ⟨r,rs,p,pr,(edges p).mpr ⟨s,sw,a,ay,t,tw,r,pr,rs,edge⟩⟩

theorem gh_slice_arena_positions_unique {w X Y G L d W W' : M.Domain}
    (h : GhSliceArenaPositions Z w X Y G L d W) (k : GhSliceArenaPositions Z w X Y G L d W') : W=W' :=
  Z.1.eq_of_same_members W W' fun s => (h s).trans (k s).symm

include Z in
theorem gh_slice_arena_edges_unique {w Ar Ops W Y E E' : M.Domain}
    (h : GhSliceArenaEdges (M:=M) w Ar Ops W Y E) (k : GhSliceArenaEdges (M:=M) w Ar Ops W Y E') : E=E' :=
  Z.1.eq_of_same_members E E' fun p => (h p).trans (k p).symm

#print axioms gh_slice_arena_positions_exists
#print axioms gh_slice_arena_edges_exists
#print axioms gh_slice_arena_edge_iff
end UltimateL.Intro.RankMarker
