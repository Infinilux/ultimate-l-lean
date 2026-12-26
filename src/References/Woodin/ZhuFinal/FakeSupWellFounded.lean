import FakeSupCompare
import YesMetaZFC.SetTheory.CountableChoice
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

theorem fake_sup_strict_trans {w R a A B C : M.Domain} (oa : M.IsOrdinal a)
    (bf : M.IsSetFunctionFromTo J B R a) (af : M.IsSetFunctionFromTo J A R a)
    (ab : FakeSupStrict Z w R a A B) (bc : FakeSupStrict Z w R a B C) :
    FakeSupStrict Z w R a A C :=
  ⟨fake_sup_trans Z oa bf ab.1 bc.1,fun ca => bc.2 (fake_sup_trans Z oa af ca ab.1)⟩

set_predicate FakeSupStep / fakeSupStep_m (w R a P Q i f) in M using Z,J :=
  ⟪∃ j ∈ w,Formula.satisfies_isSuccessor_iff(j,i) ∧ ∃ A ∈ P,∃ B ∈ P,
    rd_entry0_sat_l(i,A,Q) ∧ rd_entry0_sat_l(j,B,Q) ∧ FakeSupDefeat(w,R,a,B,A,f)⟫

/-- DC on actual sets chooses the internal family of delayed responses.
The fixed-chart construction solves the infinite backward equations,
producing a literal descending sequence of ordinals, contradiction. -/
theorem fake_sup_no_descent {w R a P Q : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oa : M.IsOrdinal a) (all : ∀ A,M.mem A P→M.IsSetFunctionFromTo J A R a)
    (qf : M.IsSetFunctionFromTo J Q w P)
    (desc : ∀ i j A B,M.SuccessorOf j i → Rd_entry_d i A Q → Rd_entry_d j B Q →
       FakeSupStrict Z w R a B A) : False := by
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z J R R
  obtainₛ U,ur := ⟪w ∪ Y⟫
  obtainₛ C,_rel,cr := ⟪i, f ∈ U | f∈Y ∧ FakeSupStep(w,R,a,P,Q,i,f)⟫ using J
  have total (i : M.Domain) (iw : M.mem i w) : ∃ f,M.mem f Y ∧ Rd_entry_d i f C := by
    obtain ⟨j,ij,jw⟩ := real.1.1.2 i iw
    obtain ⟨A,aP,ia⟩ := qf.2.2 i iw
    obtain ⟨B,bP,jb⟩ := qf.2.2 j jw
    obtain ⟨f,law⟩ := fake_sup_strict_delay Z real ad oa (all A aP) (all B bP) (desc i j A B ij ia jb)
    have fy := (space f).mpr law.1.1
    exact ⟨f,fy,(cr i f).mpr ⟨(ur i).mpr (.inl iw),(ur f).mpr (.inr fy),fy,j,jw,ij,A,aP,B,bP,ia,jb,law⟩⟩
  obtain ⟨E,ef,er⟩ := dc_uniformize_l Z real.1 dc total
  have slow i f (edge : Rd_entry_d i f E) : GhOneDelay Z w R f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,law⟩ := (cr i f).mp (er i f edge)
    exact law.1
  obtain ⟨L,lf,eqn⟩ := gh_solve_response_equations Z real (fn0_function_l K ef)
    (fun i f e=> (slow i f e).1)
    (fun i f p q x x' y y' edge pw pq xy x'y' near =>
      (slow i f edge).2 p pw q
        (show M.mem q w from by obtain ⟨s,sp,sw⟩ := real.1.1.2 p pw; exact (sp.eq Z.1 pq) ▸ sw) pq
        x ((slow i f edge).1.input_mem_of_pairMember xy)
        x' ((slow i f edge).1.input_mem_of_pairMember x'y')
        y ((slow i f edge).1.output_mem_of_pairMember xy)
        y' ((slow i f edge).1.output_mem_of_pairMember x'y') xy x'y' near)
  obtainₛ (point) F,ff,fr := ⟪i∈w ↦ k∈a | ∃ A∈P,∃ x∈R,
    rd_entry0_sat_l(i,A,Q) ∧ rd_entry0_sat_l(i,x,L) ∧ rd_entry0_sat_l(x,k,A)⟫ using J
  case value =>
    intro i iw
    obtain ⟨A,aP,ia⟩ := qf.2.2 i iw
    obtain ⟨x,xR,ix⟩ := lf.2.2 i iw
    obtain ⟨k,ka,xk⟩ := (all A aP).2.2 x xR
    refine ⟨k,ka,⟨A,aP,x,xR,ia,ix,xk⟩,?_⟩
    rintro t ⟨B,bP,y,yR,ib,iy,yt⟩
    obtain rfl := qf.1.2 i A B ia ib
    obtain rfl := lf.1.2 i x y ix iy
    exact (all A aP).1.2 x k t xk yt
  have falling i j k l (ij:M.SuccessorOf j i) (ik:Rd_entry_d i k F) (jl:Rd_entry_d j l F) : M.mem l k := by
    obtain ⟨_,A,aP,x,xR,ia,ix,xk⟩ := (fr i k).mp ik
    obtain ⟨_,B,bP,y,yR,jb,jy,yl⟩ := (fr j l).mp jl
    obtain ⟨f,fy,if'⟩ := (fn0_function_l K ef).2.2 i (ff.input_mem_of_pairMember ik)
    obtain ⟨_,_,_,j',_,ij',A',_,B',_,ia',jb',law⟩ := (cr i f).mp (er i f if')
    obtain rfl := ij.eq Z.1 ij'
    obtain rfl := qf.1.2 i A A' ia ia'
    obtain rfl := qf.1.2 j B B' jb jb'
    obtain ⟨x',x'R,yx'⟩ := law.1.1.2.2 y yR
    have ix' := eqn i j f y x' ij if' jy yx'
    obtain rfl := lf.1.2 i x x' ix ix'
    exact law.2 y yR x xR l (ff.output_mem_of_pairMember jl) k (ff.output_mem_of_pairMember ik) yx' yl xk
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z J ff.1 ff.2.1
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨k,_,zk⟩ := ff.2.2 z zw
  obtain ⟨l,lV,min⟩ := KP.mem_minimal_exists_d K ⟨k,(vr k).mpr ⟨z,zk⟩⟩
  obtain ⟨i,il⟩ := (vr l).mp lV
  obtain ⟨j,ij,jw⟩ := real.1.1.2 i (ff.input_mem_of_pairMember il)
  obtain ⟨t,_,jt⟩ := ff.2.2 j jw
  exact min t ((vr t).mpr ⟨j,jt⟩) (falling i j l t ij il jt)

/-- Internal minimality on every actual nonempty family of ordinal-valued
functions, not on host-coded or externally selected families. -/
theorem fake_sup_minimum {w R a P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oa : M.IsOrdinal a) (all : ∀ A,M.mem A P→M.IsSetFunctionFromTo J A R a)
    (nonempty : ∃ A,M.mem A P) :
    ∃ A,M.mem A P ∧ ∀ B,M.mem B P→¬FakeSupStrict Z w R a B A := by
  obtain ⟨A,aP⟩ := nonempty
  apply Classical.byContradiction
  intro no
  obtainₛ L,_rel,lr := ⟪A, B ∈ P | FakeSupStrict(w,R,a,B,A)⟫ using J
  have next (A : M.Domain) (aP : M.mem A P) : ∃ B,M.mem B P ∧ Rd_entry_d A B L := by
    obtain ⟨B,bP,lt⟩ : ∃ B,M.mem B P ∧ FakeSupStrict Z w R a B A :=
      Classical.byContradiction fun h=> no ⟨A,aP,fun B bP lt=>h ⟨B,bP,lt⟩⟩
    exact ⟨B,bP,(lr A B).mpr ⟨aP,bP,lt⟩⟩
  obtain ⟨Q,qf,_,step⟩ := dc P L A aP next
  exact fake_sup_no_descent Z real ad dc oa all qf
    (fun i j A B ij ia jb=>((lr A B).mp (step i j A B ij ia jb)).2.2)

#print axioms fake_sup_no_descent
#print axioms fake_sup_minimum
end UltimateL.RouteUniform
