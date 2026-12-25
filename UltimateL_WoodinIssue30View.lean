import UltimateL_WoodinIssue30FilterPath
/-!
# Issue 30: align the pointed models by pulling down one upper generic

A View contains actual quotient extensions, old checks, the real
generic filter-name value, the resulting real, and the commuting
square. The upper model need not consider the old order pointed.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {N D : Structure.{0}} {τ : UnarySchema 3}
  {w L P V : M.Domain}

structure Issue30View (Z : M.Models ZF) (d : FullMap M N) (b : FullMap N D)
    (w L P V : M.Domain) (ord : Issue30Order (issue30PointedSchema τ) P V)
    (G : N.Domain → Prop) where
  gen : Generic_d M P V P (G ∘ d.map)
  k : FullMap M (extension_l M Z P V P (G ∘ d.map))
  check : ∀ a, Gval_d M P V P (G ∘ d.map) a (k.map a)
  H : (extension_l M Z P V P (G ∘ d.map)).Domain
  read : ∀ t, (extension_l M Z P V P (G ∘ d.map)).mem t H ↔
    ∃ q, G (d.map q) ∧ k.map q = t
  h : (extension_l M Z P V P (G ∘ d.map)).Domain
  path : Issue30Path (preserves_zf_l ord.1 Z gen) (k.map w) (k.map L) H h
  only : ∀ x, Issue30Path (preserves_zf_l ord.1 Z gen) (k.map w) (k.map L) H x → h = x
  f : FullMap (extension_l M Z P V P (G ∘ d.map)) D
  sq : ∀ a, f.map (k.map a) = b.map (d.map a)

theorem issue30_make_view (ZN : N.Models ZF) (d : FullMap M N)
    (hw : M.IsOmega w) (sp : Fseq_space_d I w w L)
    (ord : Issue30Order (issue30PointedSchema τ) P V)
    {B R : N.Domain} (sameP : d.map P = B) (sameV : d.map V = R)
    {G : N.Domain → Prop} (gen : Generic_d N B R B G)
    (b : FullMap N (extension_l N ZN B R B G))
    (check : ∀ a, Gval_d N B R B G a (b.map a)) :
    Nonempty (Issue30View Z d b w L P V ord G) := by
  subst B R
  have low := gen.ground_pull_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full
  have O := image_cond_order_l (ZF.modelsKP Z) ZN.1 d.map d.inj d.full ord.1
  obtain ⟨p,gp⟩ := low.inhabited
  obtain ⟨k,ck,kf,ki⟩ := check_map_l ord.1 Z low gp
  have kg x := (gval_check_map_l ord.1 Z low gp k ck x (k x)).mpr rfl
  obtain ⟨H,read,_⟩ := Generic_d.value_set_l Z ord.1 low k kg
  obtain ⟨h,path,only⟩ := issue30_generic_path Z hw sp ord low k kg H read
  obtain ⟨j,_,push⟩ := issue30_same_square Z ZN d ord.1 gen
  refine ⟨⟨low,⟨k,ki,kf⟩,kg,H,read,h,path,only,j,?_⟩⟩
  intro a
  obtain ⟨u,cu,_,_⟩ := check_map_l O ZN gen (b:=d.map p) gp
  have val := gval_check_map_l O ZN gen (b:=d.map p) gp u cu
  exact ((val _ _).mp (push a _ (kg a))).symm.trans ((val _ _).mp (check _))

variable {d : FullMap M N} {b : FullMap N D} {G : N.Domain → Prop}
  {ord : Issue30Order (issue30PointedSchema τ) P V}

theorem issue30_view_branch (view : Issue30View Z d b w L P V ord G) (p : M.Domain)
    (gp : G (d.map p)) : Branch_d (b.map (d.map L)) (b.map (d.map p)) (view.f.map view.h) := by
  rw [← view.sq L,← view.sq p]
  exact (issue30_branch_image view.f).mp (view.path.2 _ ((view.read _).mpr ⟨p,gp,rfl⟩))

theorem issue30_view_real (ZD : D.Models ZF) (view : Issue30View Z d b w L P V ord G) :
    Structure.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZD)) (view.f.map view.h)
      (b.map (d.map w)) (b.map (d.map w)) := by
  rw [← view.sq w]
  exact image_function_l view.f.map view.f.inj view.f.full view.path.1

variable {B : Structure.{0}} (ZB : B.Models ZF) (ZN : N.Models ZF)
  {v T A U : B.Domain} {e : FullMap B N}
  {other : Issue30Order (issue30PointedSchema τ) A U}

include ZN in
theorem issue30_view_agreement (ZD : D.Models ZF) (hw : M.IsOmega w)
    (sp : Fseq_space_d I w w L) (hv : B.IsOmega v)
    (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP ZB)) v v T)
    (same : d.map P = e.map A)
    (left : Issue30View Z d b w L P V ord G)
    (right : Issue30View ZB e b v T A U other G) :
    left.f.map left.h = right.f.map right.h := by
  obtain ⟨ew,el⟩ := issue30_same_words Z ZN d hw sp ZB e hv fs
  have h := issue30_view_real Z ZD left
  have g := issue30_view_real ZB ZD right
  rw [← ew] at g
  apply issue30_unique_above_filter Z ZD (issue30Chain d b) hw sp ord left.gen h g
    (issue30_view_branch Z left)
  intro p gp
  have dp := d.mem.mpr (left.gen.proper p gp).1
  rw [same] at dp
  obtain ⟨q,_,eq⟩ := (e.full A _).mp dp
  change Branch_d (b.map (d.map L)) (b.map (d.map p)) (right.f.map right.h)
  rw [el,← eq]
  exact issue30_view_branch ZB right q (eq.symm ▸ (show G (d.map p) from gp))

#print axioms issue30_make_view
#print axioms issue30_view_agreement
end UltimateL.Intro.WeakCollapse
