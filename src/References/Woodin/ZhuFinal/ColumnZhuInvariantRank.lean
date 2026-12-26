import ColumnZhuOrdinalGenericRank
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate ZhuInvariant / zhuInvariant_m (b f) in M using Z.1,K :=
  ⟪∀ x y d i j,rd_entry0_sat_l(x,d,b)∧rd_entry0_sat_l(y,d,b)∧
      rd_entry0_sat_l(x,i,f)∧rd_entry0_sat_l(y,j,f)→i=j⟫

set_predicate ZhuFactor / zhuFactor_m (b f h) in M using Z.1,K :=
  ⟪∀ x d i,rd_entry0_sat_l(x,d,b)→
      (rd_entry0_sat_l(x,i,f)↔rd_entry0_sat_l(d,i,h))⟫

include Z in
theorem zhu_invariant_factor {R D b f γ:M.Domain}
    (bf:M.IsSetFunctionFromTo J b R D) (bo:M.IsSetSurjectiveOnto J b R D)
    (ff:M.IsSetFunctionFromTo J f R γ) (inv:ZhuInvariant (M:=M) b f):
    ∃h,M.IsSetFunctionFromTo J h D γ∧ZhuFactor (M:=M) b f h:=by
  obtainₛ (point) h,hf,read := ⟪d ∈ D ↦ i ∈ γ | ∃ x ∈ R,rd_entry0_sat_l(x,d,b)∧rd_entry0_sat_l(x,i,f)⟫ using J
  case value =>
    intro d dd
    obtain ⟨x,xr,xd⟩:=bo d dd
    obtain ⟨i,ig,xi⟩:=ff.2.2 x xr
    refine ⟨i,ig,⟨x,xr,xd,xi⟩,?_⟩
    rintro j ⟨y,yr,yd,yj⟩
    exact Z.1.eq_of_same_members _ _ (inv x y d i j ⟨xd,yd,xi,yj⟩)
  refine ⟨h,hf,?_⟩
  intro x d i xd
  constructor
  · intro xi
    exact (read d i).mpr ⟨bf.output_mem_of_pairMember xd,x,bf.input_mem_of_pairMember xd,xd,xi⟩
  · intro di
    obtain ⟨_,y,yr,yd,yi⟩:=(read d i).mp di
    obtain ⟨j,_,xj⟩:=ff.2.2 x (bf.input_mem_of_pairMember xd)
    exact (Z.1.eq_of_same_members _ _ (inv x y d j i ⟨xd,yd,xj,yi⟩)) ▸ xj

include Z in
theorem zhu_factor_lift {R D b h γ:M.Domain}
    (bf:M.IsSetFunctionFromTo J b R D) (hf:M.IsSetFunctionFromTo J h D γ):
    ∃f,M.IsSetFunctionFromTo J f R γ∧ZhuInvariant (M:=M) b f∧ZhuFactor (M:=M) b f h:=by
  obtainₛ f,ff,read := ⟪h ∘ b⟫ via bf,hf
  refine ⟨f,ff,?_,?_⟩
  · rintro x y d i j ⟨xd,yd,xi,yj⟩
    obtain ⟨_,u,xu,ui⟩:=(read x i).mp xi
    obtain ⟨_,v,yv,vj⟩:=(read y j).mp yj
    have du:=bf.1.2 x u d xu xd
    have dv:=bf.1.2 y v d yv yd
    exact (hf.1.2 d i j (du ▸ ui) (dv ▸ vj)) ▸ fun _=>Iff.rfl
  · intro x d i xd
    constructor
    · intro xi
      obtain ⟨_,u,xu,ui⟩:=(read x i).mp xi
      exact (bf.1.2 x u d xu xd) ▸ ui
    · intro di
      exact (read x i).mpr ⟨bf.input_mem_of_pairMember xd,d,xd,di⟩

include Z in
theorem zhu_factor_unique {R D b f h t γ:M.Domain}
    (bo:M.IsSetSurjectiveOnto J b R D)
    (hf:M.IsSetFunctionFromTo J h D γ) (tf:M.IsSetFunctionFromTo J t D γ)
    (a:ZhuFactor (M:=M) b f h) (c:ZhuFactor (M:=M) b f t):h=t:=by
  apply hf.1.1.eq_of_pairMember_iff Z.1 tf.1.1
  intro d i
  constructor
  · intro di
    obtain ⟨x,xr,xd⟩:=bo d (hf.input_mem_of_pairMember di)
    exact (c x d i xd).mp ((a x d i xd).mpr di)
  · intro di
    obtain ⟨x,xr,xd⟩:=bo d (tf.input_mem_of_pairMember di)
    exact (a x d i xd).mp ((c x d i xd).mpr di)

include Z in
/-- Actual ordinal rank on all real functions constant on the fibers
of the actual degree map b. The underlying CC ultrafilter is on the
genuine degree set D. No choice of degree representatives. -/
theorem zhu_invariant_ordinal_rank {w R D U b F γ:M.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w)
    (bf:M.IsSetFunctionFromTo J b R D) (bo:M.IsSetSurjectiveOnto J b R D)
    (ul:Maximal_d (ℳ:=M) D U) (cc:Cc_d w D U)
    (space:M.IsFunctionSpace J F R γ)
    (ord:M.IsOrdinal γ) (ne:∃o,M.mem o γ):
    ∃I δ k G q,M.IsOrdinal δ∧
      (∀f,M.mem f I↔M.mem f F∧ZhuInvariant (M:=M) b f)∧
      M.IsSetFunctionFromTo J k I δ∧M.IsSetSurjectiveOnto J k I δ∧
      M.IsFunctionSpace J G D γ∧M.IsSetFunctionFromTo J q G δ∧M.IsSetSurjectiveOnto J q G δ∧
      (∀h t a c,Rd_entry_d h a q→Rd_entry_d t c q→
        (a=c↔Rp_eq_d γ U h t)∧
        (M.mem a c↔∃A,M.mem A U∧∀d,M.mem d A→Rq_point_d γ h t d))∧
      ∀f h a c,Rd_entry_d f a k→Rd_entry_d h c q→ZhuFactor (M:=M) b f h→a=c:=by
  obtain ⟨G,δ,q,rank⟩:=rq_ordinal_quotient_l Z hw dc ord ne ul cc
  obtainₛ I,ir := ⟪f ∈ F | ZhuInvariant(b,f)⟫
  obtainₛ (point) k,kf,read := ⟪f ∈ I ↦ a ∈ δ | ∃h ∈ G,ZhuFactor(b,f,h)∧rd_entry0_sat_l(h,a,q)⟫ using J
  case value =>
    intro f fI
    obtain ⟨h,hf,fac⟩:=zhu_invariant_factor Z bf bo ((space f).mp ((ir f).mp fI).1) ((ir f).mp fI).2
    obtain ⟨a,ad,ha⟩:=rank.function.2.2 h ((rank.space h).mpr hf)
    refine ⟨a,ad,⟨h,(rank.space h).mpr hf,fac,ha⟩,?_⟩
    rintro c ⟨t,tG,tf,tc⟩
    have eq:=zhu_factor_unique Z bo hf ((rank.space t).mp tG) fac tf
    exact rank.function.1.2 h a c ha (eq.symm ▸ tc)
  refine ⟨I,δ,k,G,q,rank.ordinal,ir,kf,?_,rank.space,rank.function,rank.onto,rank.read,?_⟩
  · intro a ad
    obtain ⟨h,hG,ha⟩:=rank.onto a ad
    obtain ⟨f,ff,inv,fac⟩:=zhu_factor_lift Z bf ((rank.space h).mp hG)
    have fI: M.mem f I:=(ir f).mpr ⟨(space f).mpr ff,inv⟩
    exact ⟨f,fI,(read f a).mpr ⟨fI,h,hG,fac,ha⟩⟩
  · intro f h a c fa hc fac
    obtain ⟨_,t,tG,tf,ta⟩:=(read f a).mp fa
    have hG:=rank.function.input_mem_of_pairMember hc
    have eq:=zhu_factor_unique Z bo ((rank.space t).mp tG) ((rank.space h).mp hG) tf fac
    exact rank.function.1.2 h a c (eq ▸ ta) hc

#print axioms zhu_invariant_ordinal_rank
end UltimateL.RouteCol
