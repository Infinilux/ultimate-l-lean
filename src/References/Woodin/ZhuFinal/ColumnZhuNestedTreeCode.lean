import ColumnZhuNestedNodeCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M N X:Structure.{0}} (Z:M.Models ZF)(ZN:N.Models ZF)(ZX:X.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
local_alias "K" => kp_pair_l (ZF.modelsKP ZX)
set_option maxHeartbeats 6500000

include Z in
theorem zhu_nested_tree_code {w Ω P Q Y F T:M.Domain}(hw:M.IsOmega w)(oΩ:M.IsOrdinal Ω)
    (pp:M.IsCartesianProduct I P w Ω)(qp:M.IsCartesianProduct I Q w P)(pair:M.IsCartesianProduct I Y w Q)(space:Fseq_space_d I w Y F)(sub:M.MemberSubset T F):
    ∃ C,(∀c,M.mem c C→M.IsOrdinal c)∧
      ∀ c,M.mem c C↔∃ s,M.mem s T∧ZhuNestedNode Z w s c:=by
  let ρ:Env M 1:=⟨fun _=>w,fun _=>w⟩
  let φ:BinarySchema 1:={code:=closedₛ zhuNestedNode_m (.bound 2) (.bound 1) .newest}
  have sat s c:φ.denote ρ s c↔ZhuNestedNode Z w s c:=by
    simp only [φ,schema_eval]
    exact zhuNestedNode_sat_l Z _ _ _ _
  obtain ⟨C,read⟩:=ZF.exists_functionalImageOn Z φ ρ T
    (fun s hs=>by obtain ⟨c,cc⟩:=zhu_nested_node_exists Z hw oΩ pp qp pair space (sub s hs);exact ⟨c,(sat _ _).mpr cc⟩)
    (fun s hs a b ha hb=>zhu_nested_node_unique Z hw ((sat _ _).mp ha) ((sat _ _).mp hb))
  have law c: M.mem c C↔∃ s,M.mem s T∧ZhuNestedNode Z w s c:=
    (read c).trans (exists_congr fun s=>and_congr_right fun _=>sat s c)
  exact ⟨C,fun c hc=>by obtain ⟨s,hs,h,cc,_,_⟩:=(law c).mp hc; exact oc_seq_ordinal_l I Z cc,law⟩

include Z ZN ZX in
/-- Exact decoding of a carried ordinal-node table in a different actual ZF model.
    The two literal alphabets agree in the common model. The copied tree is a
    literal set, not a putative quotient or code with only some branches. -/
theorem zhu_nested_tree_decode (e:FullMap M X)(j:FullMap N X)
    {w Ω P Q Y F T C:M.Domain}{w' Ω' P' Q' Y' F' C':N.Domain}
    (hw:M.IsOmega w)(hw':N.IsOmega w')(oΩ:M.IsOrdinal Ω)(oΩ':N.IsOrdinal Ω')
    (pp:M.IsCartesianProduct I P w Ω)(qp:M.IsCartesianProduct I Q w P)(pair:M.IsCartesianProduct I Y w Q)(pp':N.IsCartesianProduct J P' w' Ω')(qp':N.IsCartesianProduct J Q' w' P')(pair':N.IsCartesianProduct J Y' w' Q')
    (space:Fseq_space_d I w Y F)(space':Fseq_space_d J w' Y' F')
    (we:e.map w=j.map w')(ae:e.map Ω=j.map Ω')(ce:e.map C=j.map C')
    (tree:Tree_d F T)
    (code:∀ c,M.mem c C↔∃ s,M.mem s T∧ZhuNestedNode Z w s c):
    ∃ T',j.map T'=e.map T∧Tree_d F' T'∧j.map Y'=e.map Y∧j.map F'=e.map F∧j.map P'=e.map P∧j.map Q'=e.map Q:=by
  have p1:=image_product_l (hEN := ZX.1) (hPN := KP.exists_pair (ZF.modelsKP ZX)) e.map e.inj e.full pp
  have p1':=image_product_l (hEN := ZX.1) (hPN := KP.exists_pair (ZF.modelsKP ZX)) j.map j.inj j.full pp'
  have pEq:j.map P'=e.map P:=ZX.1.eq_of_same_members _ _ fun p=>by rw [p1' p,p1 p,we,ae]
  have p2:=image_product_l (hEN := ZX.1) (hPN := KP.exists_pair (ZF.modelsKP ZX)) e.map e.inj e.full qp
  have p2':=image_product_l (hEN := ZX.1) (hPN := KP.exists_pair (ZF.modelsKP ZX)) j.map j.inj j.full qp'
  have qEq:j.map Q'=e.map Q:=ZX.1.eq_of_same_members _ _ fun p=>by rw [p2' p,p2 p,we,pEq]
  have kp:=image_product_l (hEN := ZX.1) (hPN := KP.exists_pair (ZF.modelsKP ZX)) e.map e.inj e.full pair
  have kp':=image_product_l (hEN := ZX.1) (hPN := KP.exists_pair (ZF.modelsKP ZX)) j.map j.inj j.full pair'
  have yEq:j.map Y'=e.map Y:=ZX.1.eq_of_same_members _ _ fun p=>by rw [kp' p,kp p,we,qEq]
  have hwX:=image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZX) hw
  have hwX':=image_omega_kp_l j.map j.inj j.full ZN (ZF.modelsKP ZX) hw'
  have fs:=image_fseq_l Z ZX e.map e.inj e.full hw hwX space
  have fs':=image_fseq_l ZN ZX j.map j.inj j.full hw' hwX' space'
  have fEq:j.map F'=e.map F:=by
    apply ZX.1.eq_of_same_members
    intro p; rw [fs' p,fs p,we,yEq]
  obtainₛ T',read := ⟪s ∈ F' | ∃ c ∈ C', zhuNestedNode_sat_l(w',s,c)⟫ using J
  have law s: N.mem s T'↔N.mem s F'∧∃ c,N.mem c C'∧ZhuNestedNode ZN w' s c:=read s
  have eq:j.map T'=e.map T:=by
    apply ZX.1.eq_of_same_members
    intro x
    constructor
    · intro xT
      obtain ⟨s,hs,rfl⟩:=(j.full T' x).mp xT
      obtain ⟨sF,c,cc,cs⟩:=(law s).mp hs
      obtain ⟨d,dc,de⟩:=(e.full C (j.map c)).mp (ce.symm ▸ j.mem.mpr cc)
      obtain ⟨t,tT,dt⟩:=(code d).mp dc
      have ts:=zhu_nested_node_image Z ZX e hw dt
      have ss:=zhu_nested_node_image ZN ZX j hw' cs
      have sFn: X.IsSetFunction K (j.map s):=by
        obtain ⟨n,nw,sf⟩:=(fs' _).mp (j.mem.mpr sF)
        exact sf.1
      have tFn: X.IsSetFunction K (e.map t):=by
        obtain ⟨n,nw,tf⟩:=(fs _).mp (e.mem.mpr (tree.1 t tT))
        exact tf.1
      have st:=zhu_nested_node_injective ZX hwX tFn sFn ts (we.symm ▸ de ▸ ss)
      exact st ▸ e.mem.mpr tT
    · intro xT
      obtain ⟨s,sT,rfl⟩:=(e.full T x).mp xT
      have fmem := e.mem.mpr (tree.1 s sT)
      obtain ⟨t,tF,te⟩:=(j.full F' (e.map s)).mp (fEq.symm ▸ fmem)
      obtain ⟨c,cs⟩:=zhu_nested_node_exists Z hw oΩ pp qp pair space (tree.1 s sT)
      have cc: M.mem c C :=(code c).mpr ⟨s,sT,cs⟩
      obtain ⟨d,dc,de⟩:=(j.full C' (e.map c)).mp (ce ▸ e.mem.mpr cc)
      obtain ⟨a,acode⟩:=zhu_nested_node_exists ZN hw' oΩ' pp' qp' pair' space' tF
      have h:=zhu_nested_node_image Z ZX e hw cs
      have k:=zhu_nested_node_image ZN ZX j hw' acode
      have same:=zhu_nested_node_unique ZX hwX h (we.symm ▸ te ▸ k)
      have ad:j.map a=j.map d:=same.symm.trans de.symm
      have ae:=j.inj ad
      exact te ▸ j.mem.mpr ((law t).mpr ⟨tF,d,dc,ae ▸ acode⟩)
  have tr:=image_tree_l e.map e.inj e.full tree
  have tr':Tree_d (j.map F') (j.map T'):=fEq.symm ▸ eq.symm ▸ tr
  have back:Tree_d F' T':=by
    refine ⟨fun s hs=>j.mem.mp (tr'.1 _ (j.mem.mpr hs)),?_⟩
    intro s st t tf pref
    exact j.mem.mp (tr'.2 _ (j.mem.mpr st) _ (j.mem.mpr tf)
      ((image_subset_iff_l j.map j.inj j.full).mpr pref))
  exact ⟨T',eq,back,yEq,fEq,pEq,qEq⟩
#print axioms zhu_nested_tree_code
#print axioms zhu_nested_tree_decode
end UltimateL.RouteCol
