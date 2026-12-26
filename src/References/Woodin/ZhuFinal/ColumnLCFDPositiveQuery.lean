import ColumnLCFDReflectionFilter
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

-- The atomic and edge tables are computed before any validity set.
-- All occurrences of "the next query is valid" are positive.
set_predicate LCObEdge / lcObEdge_m (w R E H c r s) in M using Z,I,Z.1 :=
  ⟪∃t∈R,GhSplit(w,t,r,s)∧LCQuery(E,H,c,t)⟫
set_predicate LCPostfixed / lcPostfixed_m (w R B E H c U) in M using Z,I,Z.1 :=
  ⟪U⊆R∧∀r∈U,LCQuery(B,H,c,r)∧∀s∈R,LCObEdge(w,R,E,H,c,r,s)→s∈U⟫
set_predicate LCPositiveValid / lcPositiveValid_m (w R B E H c r) in M using Z,I,Z.1 :=
  ⟪∃U,r∈U∧LCPostfixed(w,R,B,E,H,c,U)⟫

/-- Genuine greatest positive satisfaction set. No external infinite
path, no self-referential truth axiom. It is exactly the union of the
actual internally postfixed subsets of the real carrier. -/
theorem positive_valid_set {w R B E H c:M.Domain}:
    ∃V,LCPostfixed Z w R B E H c V∧
      ∀r,M.mem r V↔LCPositiveValid Z w R B E H c r:=by
  obtainₛ V,vr:=⟪r∈R | LCPositiveValid(w,R,B,E,H,c,r)⟫
  have read r : M.mem r V↔LCPositiveValid Z w R B E H c r:=
    ⟨fun h=>((vr r).mp h).2,fun h=>by
      obtain ⟨U,ru,post⟩:=h
      exact (vr r).mpr ⟨post.1 r ru,U,ru,post⟩⟩
  refine ⟨V,⟨fun r rv=>((vr r).mp rv).1,?_⟩,read⟩
  intro r rv
  obtain ⟨U,ru,post⟩:=(read r).mp rv
  exact ⟨(post.2 r ru).1,fun s sr rs=>(read s).mpr ⟨U,(post.2 r ru).2 s sr rs,post⟩⟩

theorem positive_valid_equation {w R B E H c r:M.Domain}:
    LCPositiveValid Z w R B E H c r↔M.mem r R∧LCQuery (M:=M) B H c r∧
      ∀s,M.mem s R→LCObEdge Z w R E H c r s→LCPositiveValid Z w R B E H c s:=by
  constructor
  · rintro ⟨U,ru,post⟩
    exact ⟨post.1 r ru,(post.2 r ru).1,fun s sr rs=>⟨U,(post.2 r ru).2 s sr rs,post⟩⟩
  · rintro ⟨rr,atom,next⟩
    obtain ⟨V,post,read⟩:=positive_valid_set Z (w:=w) (R:=R) (B:=B) (E:=E) (H:=H) (c:=c)
    obtain ⟨W,wr⟩:=KP.exists_insert K V r
    have good:LCPostfixed Z w R B E H c W:=by
      refine ⟨fun s sw=>((wr s).mp sw).elim (post.1 s) (fun e=>e.symm ▸ rr),?_⟩
      intro s sw
      rcases (wr s).mp sw with sv|rfl
      · exact ⟨(post.2 s sv).1,fun t tr st=>(wr t).mpr (.inl ((post.2 s sv).2 t tr st))⟩
      · exact ⟨atom,fun t tr st=>(wr t).mpr (.inl ((read t).mpr (next t tr st)))⟩
    exact ⟨W,(wr r).mpr (.inr rfl),good⟩

/-- A compound base query that requires all actual columns of all
listed outputs is valid iff all those output queries are valid.
This is the positive self-read needed for the game of common legal
outputs, rather than an unlicensed universal truth predicate. -/
theorem positive_output_query {w R Ar J B E H c r:M.Domain}
    (rr:M.mem r R) (atom:LCQuery (M:=M) B H c r)
    {Y:M.Domain}
    (edge:∀s,M.mem s R→(LCObEdge Z w R E H c r s↔
      ∃u,M.mem u Y∧∃i,M.mem i w∧VpSequenceRead (M:=M) w Ar J u i s)):
    LCPositiveValid Z w R B E H c r↔
      ∀u,M.mem u Y→∀i,M.mem i w→∀s,M.mem s R→VpSequenceRead (M:=M) w Ar J u i s→
        LCPositiveValid Z w R B E H c s:=by
  -- Arithmetic inputs are only needed when realizing Y internally;
  -- here the edges are already literal exact reads.
  constructor
  · intro h u uy i iw s sr read
    exact ((positive_valid_equation Z).mp h).2.2 s sr ((edge s sr).mpr ⟨u,uy,i,iw,read⟩)
  · intro h
    exact (positive_valid_equation Z).mpr ⟨rr,atom,fun s sr es=>by
      obtain ⟨u,uy,i,iw,read⟩:=(edge s sr).mp es
      exact h u uy i iw s sr read⟩

#print axioms positive_valid_set
#print axioms positive_valid_equation
#print axioms positive_output_query
end UltimateL.RouteCol.LCFD
