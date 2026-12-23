import UltimateL_WoodinGHDiagonalSupport

/-! Select one tree per node by the least admissible ordinal code.
Outside the small node space the table has no values. This ensures
that padding the alphabet cannot create a false diagonal hit. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

def GhNodeTable (w R F Q H L : M.Domain) : Prop :=
  M.IsSetFunction J L ∧ ∀ Y, M.MemberSubset Y F → ∃ x, M.mem x R ∧
    ∀ d, (∃ T, Rd_entry_d d T L ∧ Tp_projection_d J w w Q H T x) ↔ M.mem d Y

set_option maxHeartbeats 2300000 in
theorem gh_diagonal_table (hw : M.IsOmega w) (oe : M.IsOrdinal η)
    (pr : M.IsCartesianProduct J Q w η) (hs : Fseq_space_d J w Q H)
    (fn : M.IsSetFunction J G)
    (onto : ∀ Y, M.MemberSubset Y F → ∃ r, M.mem r R ∧ Rd_entry_d r Y G)
    (bd : ∀ d, M.mem d F → ∃ p, M.mem p η ∧ GhNodeSupport Z w R G a d p) :
    ∃ L, GhNodeTable Z w R F Q H L := by
  obtainₛ B,pow := ⟪𝒫(H)⟫
  obtainₛ V,un := ⟪F ∪ B⟫
  obtainₛ W,_rel,read := ⟪d,T ∈ V | ∃ Y, GhNodeSet(R,G,d,Y) ∧ GhTreeCode(w,R,Q,H,T,Y)⟫ using J
  have good d (df : M.mem d F) : GhLocalAnswer (M := M) B W a d := by
    obtain ⟨p,pe,D,X,Y,T,q,prod,space,col,code,b,pair,eval⟩ := bd d df
    have t := gh_extend_tree_code Z hw (oe.transitive.memberSubset pe) prod space pr hs code
    have tb := (pow T).mpr t.1.1
    exact ⟨T,tb,(read d T).mpr ⟨(un _).mpr (.inl df),(un _).mpr (.inr tb),Y,col,t⟩,
      b,pair,(ob_code_l J Z).mpr ⟨q,eval⟩⟩
  obtainₛ (point) L,lf,spec := ⟪d ∈ F ↦ T ∈ B | GhLeastValue(W,B,a,d,d,T)⟫ using J
  case value =>
    intro d df
    obtain ⟨T,h⟩ := gh_least_value Z ((gh_local_code Z).mp (good d df))
    exact ⟨T,h.1,h,fun _ h' => gh_least_value_unique Z h h'⟩
  have test d T (dt : Rd_entry_d d T L) x (xr : M.mem x R) Y (xy : Rd_entry_d x Y G) :
      Tp_projection_d J w w Q H T x ↔ M.mem d Y := by
    obtain ⟨_,_,E,col,tree⟩ := (read d T).mp ((spec _ _).mp dt).2.2.1
    refine (tree.2 x xr).trans ((col x).trans ⟨?_,fun dy => ⟨xr,Y,xy,dy⟩⟩)
    rintro ⟨_,Y',xy',dy'⟩
    exact fn.2 _ _ _ xy' xy ▸ dy'
  refine ⟨L,lf.1,?_⟩
  intro Y yf
  obtain ⟨x,xr,xy⟩ := onto Y yf
  refine ⟨x,xr,?_⟩
  intro d
  constructor
  · rintro ⟨T,dt,hit⟩
    exact (test d T dt x xr Y xy).mp hit
  intro dy
  obtain ⟨T,_,dt⟩ := lf.2.2 d (yf d dy)
  exact ⟨T,dt,(test d T dt x xr Y xy).mpr dy⟩

theorem gh_node_table_reads (table : GhNodeTable Z w R F Q H L)
    (tf : M.MemberSubset T F) :
    ∃ x, M.mem x R ∧ (GhDiagonalPath Z w Q H L x ↔ Tp_projection_d J w w Q H T x) := by
  obtain ⟨x,xr,law⟩ := table.2 T tf
  refine ⟨x,xr,?_⟩
  constructor
  · rintro ⟨b,bf,left,branches⟩
    exact ⟨b,bf,fun s sh sb => (law s).mp (branches s sh sb),left⟩
  rintro ⟨b,bf,path,left⟩
  exact ⟨b,bf,left,fun s sh sb => (law s).mpr (path s sh sb)⟩

#print axioms gh_diagonal_table
#print axioms gh_node_table_reads
end UltimateL.Intro.RankMarker
