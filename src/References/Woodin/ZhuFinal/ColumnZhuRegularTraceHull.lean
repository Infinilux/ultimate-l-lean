import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.FinitaryDirected
import YesMetaZFC.SetTheory.FinitaryHullCardinal
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.SmallBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.SetTheory.Ideal
variable {M:Structure.{0}} (AC:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

set_predicate ZhuTraceBound / zhuTraceBound_m (κ N a) in M using Z.1 :=
  ⟪∀x∈N,x∈κ→(x∈a∨Formula.satisfies_extensionalEq_iff_eq(x,a))⟫

include AC in
/-- One actual small elementary hull has an ordinal-initial trace on
the uncountable regular cutoff. A fixed native Skolem graph and its
finite-support closure, not a choice of unrelated hulls, are used. -/
theorem zhu_regular_trace_hull {w κ c X R A:M.Domain}
    (hw:M.IsOmega w) (wk:M.mem w κ) (reg:M.IsRegularCardinal J κ)
    (mdl:Smdl_d J c X R) (ak:M.MemberSubset A X) (smallA:M.CardinalLessOrEqual J A w)
    (kx:M.MemberSubset κ X):
    ∃ α N d S μ,M.mem α κ∧M.mem w α∧M.mem μ κ∧
      Ssub_d J c d X R N S∧Selem_d J w c d∧M.MemberSubset A N∧
      M.CardinalLessOrEqual J N μ∧(∀x,M.mem x α↔M.mem x N∧M.mem x κ):=by
  obtain ⟨u,C,T,L,D,F,sk⟩:=ssk_exists_l J AC hw c mdl.2.1
  obtain ⟨id,idi,_⟩:=ZF.exists_identityBijection Z J w
  have ltω:=ZF.countable_product_l J Z hw (scode_countable_l J Z hw sk.codes) ⟨id,idi⟩ sk.labels
  have ord:=reg.isCardinal.1
  have hullExists a (aκ:M.mem a κ):∃H,Fc_seed_d J w X L F A a H∧∃mu,M.mem mu κ∧M.CardinalLessOrEqual J H mu:=by
    obtainₛ B,br:=⟪A∪a⟫
    have bx:M.MemberSubset B X:=fun x xb=>((br x).mp xb).elim (ak x)
      (fun xa=>kx x (ord.transitive a aκ x xa))
    obtain ⟨mu,mκ,inf,wmu,amu⟩:=ZF.common_cardinal_l J Z ord wk wk aκ
    obtain ⟨j,ji⟩:=wmu
    obtain ⟨h,hi⟩:=smallA
    have Asmall:=ZF.exists_compositionInjection Z J hi ji
    have bsmall:=ZF.infinite_union_two_l J Z hw inf Asmall amu br
    obtain ⟨_,_,H,_,_,_,_,_,hh⟩:=ZF.fc_hull_chain_l J Z hw sk.graph bx
    have lsmall:M.CardinalLessOrEqual J L mu:=by
      obtain ⟨i,ii⟩:=ltω
      exact ZF.exists_compositionInjection Z J ii ji
    have hc:=ZFC.fc_hull_bound_l J AC hw inf sk.graph lsmall bsmall hh
    exact ⟨H,⟨fun x xa=>hh.1 x ((br x).mpr (.inl xa)),fun x xa=>hh.1 x ((br x).mpr (.inr xa)),
      hh.2.1,hh.2.2.1,fun N an yn cn=>hh.2.2.2 N
        (fun x xb=>((br x).mp xb).elim (an x) (yn x)) cn⟩,mu,mκ,hc⟩
  obtainₛ P,pw:=⟪𝒫(X)⟫
  obtainₛ (point) H,hf,hr:=⟪a∈κ ↦ N∈P | Fc_seed_d(w,X,L,F,A,a,N)⟫ using J
  case unique =>
    intro a _aκ N N' ns ns'
    exact fc_seed_unique_l J Z.1 ns ns'
  case bound =>
    intro a N _aκ ns
    exact (pw N).mpr ns.2.2.1
  have row a N (an:Rd_entry_d a N H):Fc_seed_d J w X L F A a N:=((hr a N).mp an).2
  have rowSmall a N (an:Rd_entry_d a N H):∃mu,M.mem mu κ∧M.CardinalLessOrEqual J N mu:=by
    obtain ⟨B,bs,sm⟩:=hullExists a (hf.input_mem_of_pairMember an)
    exact (fc_seed_unique_l J Z.1 bs (row a N an)) ▸ sm
  have boundExists a N (an:Rd_entry_d a N H):∃b,M.mem b κ∧ZhuTraceBound κ N b:=by
    obtain ⟨mu,mκ,nmu⟩:=rowSmall a N an
    obtainₛ Q,qr:=⟪x∈N | x∈κ⟫
    have qκ:M.MemberSubset Q κ:=fun x xq=>((qr x).mp xq).2
    obtain ⟨i,ii⟩:=ZF.exists_inclusionInjection Z J (fun x xq=>((qr x).mp xq).1)
    obtain ⟨j,ji⟩:=nmu
    obtain ⟨b,bκ,upper⟩:=(ZF.small_subset_bounded_l J Z reg qκ mκ (ZF.exists_compositionInjection Z J ii ji)).exists_bound
    exact ⟨b,bκ,fun x xn xκ=>(upper x ((qr x).mpr ⟨xn,xκ⟩)).elim Or.inr Or.inl⟩
  obtainₛ (point) B,bf,br:=⟪a∈κ ↦ b∈κ | b∈κ∧∃N,
    rd_entry0_sat_l(a,N,H)∧ZhuTraceBound(κ,N,b)∧∀v∈b,¬ZhuTraceBound(κ,N,v)⟫ using J
  case total =>
    intro a aκ
    obtain ⟨N,_np,an⟩:=hf.2.2 a aκ
    obtain ⟨d,dκ,db⟩:=boundExists a N an
    obtainₛ Q,qr:=⟪v∈κ | ZhuTraceBound(κ,N,v)⟫
    obtain ⟨b,bq,min⟩:=KP.mem_minimal_exists_d K ⟨d,(qr d).mpr ⟨dκ,db⟩⟩
    obtain ⟨bκ,bb⟩:=(qr b).mp bq
    have least v (vb:M.mem v b) (bv:ZhuTraceBound κ N v):False:=
      min v ((qr v).mpr ⟨ord.transitive b bκ v vb,bv⟩) vb
    exact ⟨b,bκ,N,an,bb,least⟩
  case unique =>
    intro a _aκ b v h h'
    obtain ⟨bκ,N,an,bb,least⟩:=h
    obtain ⟨vκ,N',an',bv,vl⟩:=h'
    obtain rfl:=hf.1.2 _ _ _ an an'
    rcases ord.compare_eq_l Z.1 bκ vκ with eq|lt|gt
    · exact eq
    · exact (vl b lt bb).elim
    · exact (least v gt bv).elim
  obtain ⟨E,club,fix⟩:=oc_fn_club_l J Z hw wk reg (fn0_of_function_l K bf)
  obtain ⟨α,aE,wa⟩:=club.2 w wk
  obtain ⟨aκ,alim,acl⟩:=(fix α).mp aE
  obtain ⟨N,_np,aN⟩:=hf.2.2 α aκ
  have ns:=row α N aN
  obtain ⟨mu,mκ,nmu⟩:=rowSmall α N aN
  obtainₛ h,hh:=⟪H ↾ α⟫ using J
  have hF:=hh.isSetFunctionFromTo hf (ord.transitive.memberSubset aκ)
  obtainₛ V,vr:=⟪ranₛ(h)⟫
  obtainₛ U,ur:=⟪⋃V⟫
  have rv B (bv:M.mem B V):∃a,M.mem a α∧Rd_entry_d a B H:=by
    obtain ⟨a,ab⟩:=(vr B).mp bv
    exact ⟨a,hF.input_mem_of_pairMember ab,((hh.2 a B).mp ab).2⟩
  have rb a B (aa:M.mem a α) (ab:Rd_entry_d a B H):M.mem B V:=(vr B).mpr ⟨a,(hh.2 a B).mpr ⟨aa,ab⟩⟩
  obtain ⟨B0,_bp,wB⟩:=hf.2.2 w wk
  have b0v:=rb w B0 wa wB
  have direct B B' (bv:M.mem B V) (b'v:M.mem B' V):
      ∃E,M.mem E V∧M.MemberSubset B E∧M.MemberSubset B' E:=by
    obtain ⟨a,aa,ab⟩:=rv B bv
    obtain ⟨b,ba,bb⟩:=rv B' b'v
    rcases alim.1.compare_eq_l Z.1 aa ba with eq|lt|gt
    · obtain rfl:=eq
      obtain rfl:=hf.1.2 _ _ _ ab bb
      exact ⟨B,bv,fun _ h=>h,fun _ h=>h⟩
    · exact ⟨B',b'v,fc_seed_mono_l J (row a B ab) (row b B' bb) ((alim.1.mem ba).transitive.memberSubset lt),fun _ h=>h⟩
    · exact ⟨B,bv,fun _ h=>h,fc_seed_mono_l J (row b B' bb) (row a B ab) ((alim.1.mem aa).transitive.memberSubset gt)⟩
  have uclosed:=ZF.fc_directed_union_l J Z hw ⟨B0,b0v⟩ ur direct (fun B bv=>by
    obtain ⟨a,_aa,ab⟩:=rv B bv
    exact (row a B ab).2.2.2.1)
  have au:M.MemberSubset A U:=fun x xa=>(ur x).mpr ⟨B0,b0v,(row w B0 wB).1 x xa⟩
  have alphau:M.MemberSubset α U:=by
    intro x xa
    obtain ⟨a,aa,xa'⟩:=alim.2.2 x xa
    obtain ⟨B,_bp,ab⟩:=hf.2.2 a (ord.transitive α aκ a aa)
    exact (ur x).mpr ⟨B,rb a B aa ab,(row a B ab).2.1 x xa'⟩
  have nu:M.MemberSubset N U:=ns.2.2.2.2 U au alphau uclosed
  have trace x:M.mem x α↔M.mem x N∧M.mem x κ:=by
    refine ⟨fun xa=>⟨ns.2.1 x xa,ord.transitive α aκ x xa⟩,?_⟩
    rintro ⟨xn,xκ⟩
    obtain ⟨B,bv,xb⟩:=(ur x).mp (nu x xn)
    obtain ⟨a,aa,ab⟩:=rv B bv
    obtain ⟨b,_bκ,ab'⟩:=bf.2.2 a (ord.transitive α aκ a aa)
    obtain ⟨_,_,N',an',bn,_⟩:=(br a b).mp ab'
    obtain rfl:=hf.1.2 _ _ _ ab an'
    have ba:=acl a b aa ab'
    exact (bn x xb xκ).elim (fun lt=>alim.1.transitive b ba x lt) (fun eq=>eq.symm ▸ ba)
  obtain ⟨d,S,sub,elem⟩:=selem_of_skolem_l J Z hw mdl sk.codes ns.2.2.1
    (sk.point_mem_l J Z hw mdl ns.2.2.2.1) (sk.closed_l J ns.2.2.1 ns.2.2.2.1)
  exact ⟨α,N,d,S,mu,aκ,wa,mκ,sub,elem,ns.1,nmu,trace⟩
#print axioms zhu_regular_trace_hull
end UltimateL.RouteCol
