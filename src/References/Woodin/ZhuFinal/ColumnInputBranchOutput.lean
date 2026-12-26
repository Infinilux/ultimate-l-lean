import ColumnOrdinalTreeClockPacket
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.RouteUniform UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse.OrdinaryMeasures UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 3300000

include Z W in
theorem vp_tree_clock_branch_output {w α Q F T L H x:N.Domain}
    (hw:N.IsOmega w) (oa:N.IsOrdinal α)
    (pq:N.IsCartesianProduct I Q w α) (fs:Fseq_space_d I w Q F) (tr:Tree_d F T)
    (_lf:N.IsSetFunctionFromTo I L w w) (hf:N.IsSetFunctionFromTo I H w w)
    (xf:N.IsSetFunctionFromTo I x w w)
    (digits:GhDigits Z (e.map w) (e.map L) (e.map H))
    (path:∃ b,M.IsSetFunctionFromTo J b (e.map w) (e.map Q)∧Branch_d (e.map F) (e.map T) b∧
      VpInputCompatible (M:=M) (e.map L) (e.map x) b):
    ∃ p y:N.Domain,N.IsSetFunctionFromTo I p w w∧N.IsSetFunctionFromTo I y w w∧
      GhSplit Z (e.map w) (e.map p) (e.map x) (e.map y)∧
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) (e.map p) := by
  obtain ⟨b,bf,bb,comp⟩:=vp_input_branch_reflect Z W e hw oa pq fs tr path
  obtainₛ (point) p,pf,pr:=⟪i∈w ↦ n∈w | ∃a k,rd_entry0_sat_l(i,a,b)∧kpair0_sat_l(a,n,k)⟫ using I
  case value =>
    intro i iw
    obtain ⟨a,aq,ia⟩:=bf.2.2 i iw
    obtain ⟨n,nw,k,kα,p⟩:=(pq a).mp aq
    refine ⟨n,nw,⟨a,k,ia,p⟩,?_⟩
    rintro m ⟨a',k',ia',p'⟩
    obtain rfl:=bf.1.2 _ _ _ ia ia'
    exact (I.injective p p').1
  obtain ⟨y,yf,yr⟩:=ZF.exists_compositionFunction W I hf pf
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  have fsp:=image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have prod:=image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pq
  have pF:=KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full pf
  have xF:=KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full xf
  have yF:=KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full yf
  have bF:=KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full bf
  have entry:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have leftRead i n:Rd_entry_d i n (e.map p)↔∃a k,Rd_entry_d i a (e.map b)∧KPair_d M a n k:=by
    constructor
    · intro pn
      obtain ⟨i',n',ip,rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pn
      obtain ⟨_,a,k,ia,pa⟩:=(pr i' n').mp ip
      exact ⟨e.map a,e.map k,(entry i' a b).mp ia,image_kpair_l e.map e.full pa⟩
    · rintro ⟨a,k,ia,pa⟩
      obtain ⟨i',a',ia',rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ia
      obtain ⟨n',k',pa',rfl,rfl⟩:=image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full pa
      exact (entry i' n' p).mp ((pr i' n').mpr ⟨bf.input_mem_of_pairMember ia',a',k',ia',pa'⟩)
  have prj:M.IsLeftFunctionProjection J (e.map p) (e.map b) (e.map w) (e.map w):=⟨pF,leftRead⟩
  have exactCompat:VpInputCompatible (M:=M) (e.map L) (e.map x) (e.map b):=(vp_input_image Z W e).mp comp
  have rx:Re_d J (e.map L) (e.map p) (e.map x):=by
    refine ⟨xF.1.1,fun i n=>⟨?_,?_⟩⟩
    · intro xn
      obtain ⟨k,kw,ik⟩:=digits.1.2.2 i (xF.input_mem_of_pairMember xn)
      obtain ⟨u,_,ku⟩:=pF.2.2 k kw
      obtain ⟨a,j,ka,pa⟩:=(leftRead k u).mp ku
      have xu:=exactCompat i k a u j ik ka pa
      exact ⟨k,ik,(xF.1.2 _ _ _ xu xn)▸ku⟩
    · rintro ⟨k,ik,kn⟩
      obtain ⟨a,j,ka,pa⟩:=(leftRead k n).mp kn
      exact exactCompat i k a n j ik ka pa
  have ry:Re_d J (e.map H) (e.map p) (e.map y):=by
    refine ⟨yF.1.1,fun i n=>⟨?_,?_⟩⟩
    · intro yn
      obtain ⟨i',n',yn',rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full yn
      obtain ⟨_,k,ik,kn⟩:=(yr i' n').mp yn'
      exact ⟨e.map k,(entry i' k H).mp ik,(entry k n' p).mp kn⟩
    · rintro ⟨k,ik,kn⟩
      obtain ⟨i',k',ik',rfl,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ik
      obtain ⟨k'',n',kn',eq,rfl⟩:=image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full kn
      have same:k''=k':=e.inj eq
      subst k''
      exact (entry i' n' y).mp ((yr i' n').mpr ⟨hf.input_mem_of_pairMember ik',k',ik',kn'⟩)
  have br:Branch_d (e.map F) (e.map T) (e.map b):=by
    intro s sf sb
    obtain ⟨s',sf',rfl⟩:=(e.full F s).mp sf
    exact e.mem.mpr (bb s' sf' ((image_subset_iff_l e.map e.inj e.full).mp sb))
  exact ⟨p,y,pf,yf,⟨e.map L,e.map H,digits,rx,ry⟩,e.map b,bF,br,prj⟩

#print axioms vp_tree_clock_branch_output
end UltimateL.RouteCol

