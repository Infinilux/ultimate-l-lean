import FakeSupRestriction
import YesMetaZFC.SetTheory.Ord.FirstCrossing
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

set_predicate RankStableCutoff / rankStableCutoff_m (w X A h m) in M :=
  ⟪∀ i∈w,¬i∈m → ∀ j∈w,¬j∈m →
    ∀ x∈X,∀ x'∈X,rd_entry0_sat_l(i,x,A) → rd_entry0_sat_l(j,x',A) →
      ∀ v,rd_entry0_sat_l(x,v,h) → rd_entry0_sat_l(x',v,h)⟫

set_predicate ScheduleAbove / scheduleAbove_m (C i m) in M using Z.1 :=
  ⟪i∈m ∧ ∀ j,(j∈i ∨ Formula.satisfies_extensionalEq_iff_eq(j,i)) → ∀ c,rd_entry0_sat_l(j,c,C) → c∈m⟫

/-- Select an actual schedule dominating the given cutoffs for every
previous internal position. Only DC on the actual countable index set
is used; no host countability of omega is assumed. -/
theorem schedule_above_cutoffs {w C : M.Domain} (hw:M.IsOmega w) (dc:Dc_d J w)
    (cf:M.IsSetFunctionFromTo J C w w) :
    ∃ B,M.IsSetFunctionFromTo J B w w ∧ ∀ i m,Rd_entry_d i m B→ScheduleAbove C i m := by
  obtainₛ R,_rel,rr := ⟪i, m∈w | ScheduleAbove(C,i,m)⟫ using J
  have total (i:M.Domain) (iw:M.mem i w) : ∃ m,M.mem m w ∧ Rd_entry_d i m R := by
    obtain ⟨b,bw,bound⟩ := ZF.omega_prefix_bound_l Z hw cf iw
    have ow := hw.isOrdinal K
    obtain ⟨c,cw,ic,bc⟩ : ∃ c,M.mem c w ∧ M.mem i c ∧ (b=c ∨ M.mem b c) := by
      rcases KP.ordinal_trichotomy_l K (ow.mem iw) (ow.mem bw) with eq|ib|bi
      · obtain ⟨q,iq,qw⟩ := hw.1.2 i iw
        exact ⟨q,qw,iq.predecessor_mem,.inr (eq ▸ iq.predecessor_mem)⟩
      · exact ⟨b,bw,ib,.inl rfl⟩
      · obtain ⟨q,iq,qw⟩ := hw.1.2 i iw
        exact ⟨q,qw,iq.predecessor_mem,.inr ((iq b).mpr (.inl bi))⟩
    refine ⟨c,cw,(rr i c).mpr ⟨iw,cw,ic,?_⟩⟩
    intro j ji k jk
    have kB := bound j k ji jk
    exact bc.elim (fun eq=>eq ▸ kB) (fun bc=>(ow.mem cw).transitive b bc k kB)
  obtain ⟨B,bf,br⟩ := dc_uniformize_l Z hw dc total
  exact ⟨B,fn0_function_l K bf,fun i m im=>((rr i m).mp (br i m im)).2.2⟩

/-- Actual rank-cutoff reindexing for universal-real propagation.
The table E contains the rank function associated with each prefix of
the prescribed universal real; rank equality supplies a native
nonexpansive comparison. We produce a reindexed parameter sequence
and a sequence of convergent real witnesses and stabilized child
ordinal vectors. -/
theorem universal_limit_reindex
    {w R Λ X A Y P G y Δ Jset E : M.Domain}
    (real:Baire_d J w R) (dc:Dc_d J w) (yr:M.mem y R)
    (oΛ:M.IsOrdinal Λ) (af:M.IsSetFunctionFromTo J A w X)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v)
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (ef:M.IsSetFunctionFromTo J E w Jset)
    (rankFns:∀ h,M.mem h Jset→M.IsSetFunctionFromTo J h X Δ)
    (stable:∀ i h,Rd_entry_d i h E→∃ m,M.mem m w∧RankStableCutoff w X A h m)
    (cmp:∀ i h x x' a,Rd_entry_d i h E→Rd_entry_d x a h→Rd_entry_d x' a h→
      ∃ f,RestrictedTransport Z w R Y Λ y G i x x' f) :
    ∃ B A' H V,M.IsSetFunctionFromTo J B w w ∧ M.IsSetFunctionFromTo J A' w X ∧
      M.IsSetFunctionFromTo J H w R ∧ M.IsSetFunctionFromTo J V w Y ∧
      (∀ i k,Rd_entry_d i k B→M.mem i k) ∧
      (∀ i k x,Rd_entry_d i k B→Rd_entry_d k x A→Rd_entry_d i x A') ∧
      (∀ i r,Rd_entry_d i r H→Initial i y r) ∧
      (∀ i x r v,Rd_entry_d i x A'→Rd_entry_d i r H→Rd_entry_d i v V→ChildNorm G x r v) ∧
      ∀ n,M.mem n w→EventualLexPrefix w Λ Y V n := by
  obtainₛ C,_rel,cr := ⟪i, m∈w | ∃ h∈Jset,rd_entry0_sat_l(i,h,E) ∧ RankStableCutoff(w,X,A,h,m)⟫ using J
  have total (i:M.Domain) (iw:M.mem i w) : ∃ m,M.mem m w∧Rd_entry_d i m C := by
    obtain ⟨h,hJ,ih⟩ := ef.2.2 i iw
    obtain ⟨m,mw,cut⟩ := stable i h ih
    exact ⟨m,mw,(cr i m).mpr ⟨iw,mw,h,hJ,ih,cut⟩⟩
  obtain ⟨C',cf0,cfr⟩ := dc_uniformize_l Z real.1 dc total
  have cf := fn0_function_l K cf0
  obtain ⟨B,bf,br⟩ := schedule_above_cutoffs Z real.1 dc cf
  obtain ⟨A',af',ar⟩ := ZF.exists_compositionFunction Z J bf af
  have compare i j x x' (ij:M.SuccessorOf j i) (ix:Rd_entry_d i x A') (jx':Rd_entry_d j x' A') :
      ∃ f,RestrictedTransport Z w R Y Λ y G i x x' f := by
    obtain ⟨iw,k,ik,kx⟩ := (ar i x).mp ix
    obtain ⟨jw,l,jl,lx'⟩ := (ar j x').mp jx'
    have kw := bf.output_mem_of_pairMember ik
    have lw := bf.output_mem_of_pairMember jl
    obtain ⟨m,mw,im⟩ := cf.2.2 i iw
    obtain ⟨_,_,h,hJ,ih,cut⟩ := (cr i m).mp (cfr i m im)
    have mk := (br i k ik).2 i (.inr rfl) m im
    have ml := (br j l jl).2 i (.inl ij.predecessor_mem) m im
    have km : ¬M.mem k m := fun km=>KP.mem_irrefl_d K k ((real.1.members_areOrdinals K k kw).transitive m mk k km)
    have lm : ¬M.mem l m := fun lm=>KP.mem_irrefl_d K l ((real.1.members_areOrdinals K l lw).transitive m ml l lm)
    obtain ⟨v,vΔ,xv⟩ := (rankFns h hJ).2.2 x (af.output_mem_of_pairMember kx)
    exact cmp i h x x' v ih xv (cut k kw km l lw lm x (af.output_mem_of_pairMember kx)
      x' (af.output_mem_of_pairMember lx') kx lx' v xv)
  obtain ⟨H,V,hf,vf,near,read,ev⟩ := universal_limit_transport Z real dc yr oΛ af' words prod gf compare
  exact ⟨B,A',H,V,bf,af',hf,vf,fun i k ik=>(br i k ik).1,
    fun i k x ik kx=>(ar i x).mpr ⟨bf.input_mem_of_pairMember ik,k,ik,kx⟩,near,read,ev⟩

#print axioms schedule_above_cutoffs
#print axioms universal_limit_reindex
end UltimateL.RouteUniform
