import ColumnLowCodeFamilyDescent
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 3000000

include Z W in
theorem vp_bounded_pair_graph_down (e:FullMap N M) {w R θ δ:N.Domain}
    (hw:N.IsOmega w) (th:Theta I R θ) (dθ:N.mem δ θ)
    (inf:N.IsInfiniteCardinal I w δ) (upper:Baire_d J (e.map w) (e.map R)) (ad:AD_d J):
    ∀ A B:N.Domain,N.MemberSubset A δ→N.MemberSubset B δ→
      ∀ F:M.Domain,M.IsSetFunctionFromTo J F (e.map A) (e.map B)→
      ∃ f,N.IsSetFunctionFromTo I f A B∧e.map f=F := by
  have ord:=inf.1.1
  obtain ⟨z,_ze,zw⟩:=hw.1.1
  have wsub:N.MemberSubset w δ:=by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) ord with eq|lt|gt
    · exact eq ▸ fun _ h=>h
    · exact ord.transitive.memberSubset lt
    · exact (ZF.cardinal_not_le_member_l I W (ZF.omega_cardinal_l I W hw) gt inf.2).elim
  have nz:∃i,N.mem i δ:=⟨z,wsub z zw⟩
  obtain ⟨n,nf,no⟩:=Classical.not_not.mp (show ¬¬∃ n,N.IsSetFunctionFromTo I n R δ∧N.IsSetSurjectiveOnto I n R δ from
    fun h=>th.2.2 δ dθ ⟨nz,h⟩)
  have io:M.IsOrdinal (e.map δ):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp ord
  have fn:=KP.kp_function_from_to_image_l k K e.map e.inj e.full nf
  have onto:=Wadge.move_onto W Z e.inj e.full no
  obtain ⟨D,dp⟩:=ZF.exists_cartesianProduct W I δ δ
  obtain ⟨id,idi,_⟩:=ZF.exists_identityBijection W I δ
  obtain ⟨j,ji⟩:=ZF.infinite_product_l I W hw inf ⟨id,idi⟩ ⟨id,idi⟩ dp
  obtain ⟨Pow,_,pow⟩:=gh_coded_powerset_ad Z k e upper ad io fn.1.2 onto ji
  have xp:M.IsCartesianProduct J (e.map D) (e.map δ) (e.map δ):=image_product_l e.map e.inj e.full dp
  intro A B As Bs F ff
  have A' := (image_subset_iff_l e.map e.inj e.full).mpr As
  have B' := (image_subset_iff_l e.map e.inj e.full).mpr Bs
  have sub:M.MemberSubset F (e.map D):=by
    intro p pf
    obtain ⟨a,b,ab⟩:=ff.1.1 p pf
    have en:Rd_entry_d a b F:=⟨p,ab,pf⟩
    exact (xp p).mpr ⟨a,A' a (ff.input_mem_of_pairMember en),b,B' b (ff.output_mem_of_pairMember en),ab⟩
  obtain ⟨f,_,eq⟩:=(e.full Pow F).mp ((pow F).mpr sub)
  have low:Fn0_d A B f:=(rq_fn_image_l W Z e.map e.inj e.full A B f).mpr (eq.symm ▸ fn0_of_function_l K ff)
  exact ⟨f,fn0_function_l k low,eq⟩

include Z W in
theorem vp_bounded_cutoff_up (e:FullMap N M) {w R θ δ:N.Domain}
    (hw:N.IsOmega w) (th:Theta I R θ) (dθ:N.mem δ θ)
    (card:N.IsLimitCardinal I δ) (wd:N.mem w δ) (upper:Baire_d J (e.map w) (e.map R)) (ad:AD_d J)
    (no:¬∃F,N.IsSetFunctionFromTo I F w δ∧∀a,N.mem a δ→∃i η,N.mem i w∧Rd_entry_d i η F∧N.mem a η):
    M.IsLimitCardinal J (e.map δ)∧
      ¬∃F,M.IsSetFunctionFromTo J F (e.map w) (e.map δ)∧
        ∀a,M.mem a (e.map δ)→∃i η,M.mem i (e.map w)∧Rd_entry_d i η F∧M.mem a η := by
  have inf:N.IsInfiniteCardinal I w δ:=⟨card.1,ZF.exists_inclusionInjection W I (card.1.1.transitive.memberSubset wd)⟩
  have down:=vp_bounded_pair_graph_down Z W e hw th dθ inf upper ad
  have oc:∀a,N.MemberSubset a δ→N.IsCardinal I a→M.IsCardinal J (e.map a):=by
    intro a as ac
    refine ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mp ac.1,?_⟩
    intro b ba eq
    obtain ⟨b₀,b₀a,rfl⟩:=(e.full a b).mp ba
    obtain ⟨f,fb⟩:=eq
    obtain ⟨g,gn,ge⟩:=down b₀ a (fun x hx=>as x (ac.1.transitive b₀ b₀a x hx)) as f fb.1.1
    have liftEntry i j:Rd_entry_d i j g↔Rd_entry_d (e.map i) (e.map j) f :=
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).trans (ge ▸ Iff.rfl)
    have inj:N.IsSetInjectionFromTo I g b₀ a:=⟨gn,fun x y z xz yz=>e.inj
      (fb.1.2 _ _ _ ((liftEntry x z).mp xz) ((liftEntry y z).mp yz))⟩
    have onto:N.IsSetSurjectiveOnto I g b₀ a:=by
      intro j ja
      obtain ⟨i,ib,ij⟩:=fb.2 (e.map j) (e.mem.mpr ja)
      obtain ⟨i₀,i₀b,rfl⟩:=(e.full b₀ i).mp ib
      exact ⟨i₀,i₀b,(liftEntry i₀ j).mpr ij⟩
    exact ac.2 b₀ b₀a ⟨g,inj,onto⟩
  refine ⟨⟨oc δ (fun _ h=>h) card.1,?_⟩,?_⟩
  · intro a ad'
    obtain ⟨a₀,a₀d,rfl⟩:=(e.full δ a).mp ad'
    obtain ⟨μ,md,mc,am⟩:=card.2 a₀ a₀d
    exact ⟨e.map μ,e.mem.mpr md,oc μ (card.1.1.transitive.memberSubset md) mc,e.mem.mpr am⟩
  · rintro ⟨F,ff,cof⟩
    obtain ⟨f,fn,fe⟩:=down w δ (card.1.1.transitive.memberSubset wd) (fun _ h=>h) F ff
    apply no
    refine ⟨f,fn,?_⟩
    intro a aδ
    obtain ⟨i,j,iw,ij,aj⟩:=cof (e.map a) (e.mem.mpr aδ)
    obtain ⟨i₀,i₀w,rfl⟩:=(e.full w i).mp iw
    obtain ⟨j₀,j₀d,rfl⟩:=(e.full δ j).mp (ff.output_mem_of_pairMember ij)
    exact ⟨i₀,j₀,i₀w,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mpr (fe.symm ▸ ij),e.mem.mp aj⟩
#print axioms vp_bounded_pair_graph_down
#print axioms vp_bounded_cutoff_up
end UltimateL.RouteCol
