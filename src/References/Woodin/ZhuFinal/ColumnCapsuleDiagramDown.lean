import ColumnCapsuleRuleImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

private theorem tuple_up {n : Nat} {v : Fin (n+1)→N.Domain} {r : N.Domain}
    (h : Rt_tuple_d v r) : Rt_tuple_d (e.map ∘ v) (e.map r) := by
  induction n generalizing r with
  | zero => exact congrArg e.map (show r=v 0 from h)
  | succ n ih =>
    obtain ⟨p,c,r⟩ := h
    exact ⟨e.map p,image_kpair_l e.map e.full c,ih r⟩

include Z in
/-- A checked countable diagram with a real/ordinal rank in an outer
model descends preserving all first-order formula truth, old domain
labels and every predecessor of an old marked node. -/
theorem fixed_ranked_diagram_down {w κ A E k D₀ R₀ row : N.Domain}
    {n} {φ : Nr_formula n} (p : Kq_num_program_d w A E k φ)
    (hw : N.IsOmega w) (dc : Dc_d I w) (d₀ : N.MemberSubset D₀ w)
    (v : Rt_env w n) (rowX : N.mem row (p.X n)) (vr : Rt_tuple_d (fun i=>(v i).val) row)
    {D R ρ : M.Domain} (_ds : M.MemberSubset D (e.map w))
    (old : M.MemberSubset (e.map D₀) D)
    (anchor : ∀i j,M.mem i (e.map w)→M.mem j (e.map D₀)→
      (Rd_entry_d i j R↔Rd_entry_d i j (e.map R₀)))
    (rf : Fn0_d (e.map w) (e.map κ) ρ)
    (strict : ∀i j a b,M.mem i (e.map w)→M.mem j (e.map w)→Rd_entry_d i j R→
      Rd_entry_d i a ρ→Rd_entry_d j b ρ→M.mem a b)
    (truth : nr_eval_d (e.map w) D R φ (fun i=>⟨e.map (v i).val,e.mem.mpr (v i).property⟩)) :
    ∃ D' R' ρ',N.MemberSubset D' w∧N.MemberSubset D₀ D'∧
      (∀i j,N.mem i w→N.mem j D₀→(Rd_entry_d i j R'↔Rd_entry_d i j R₀))∧
      Fn0_d w κ ρ'∧
      (∀i j a b,N.mem i w→N.mem j w→Rd_entry_d i j R'→Rd_entry_d i a ρ'→Rd_entry_d j b ρ'→N.mem a b)∧
      nr_eval_d w D' R' φ v := by
  let top := p.image_m W Z e.map e.inj e.full
  let v' : Rt_env (e.map w) n := fun i=>⟨e.map (v i).val,e.mem.mpr (v i).property⟩
  have vr' : Rt_tuple_d (fun i=>(v' i).val) (e.map row) := tuple_up e vr
  have rowX' : M.mem (e.map row) (top.X n) := e.mem.mpr rowX
  have ow := image_omega_kp_l e.map e.inj e.full W K' hw
  obtain ⟨f,ff,pass,root,dbits,rbits⟩ := top.cert_l Z ow v' rowX' vr' truth
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct W I w κ
  obtain ⟨h,l,hf,lf,read⟩ := cl_pair_maps_l W prod
  obtain ⟨U₀,u₀⟩ := KP.exists_unionOfTwo K A Q
  obtain ⟨U,ur⟩ := KP.exists_unionOfTwo K U₀ κ
  have au : N.MemberSubset A U := fun a aa=>(ur a).mpr (.inl ((u₀ a).mpr (.inl aa)))
  have qu : N.MemberSubset Q U := fun a aq=>(ur a).mpr (.inl ((u₀ a).mpr (.inr aq)))
  have ku : N.MemberSubset κ U := fun a ak=>(ur a).mpr (.inr ak)
  have prod' := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full prod
  have hf' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full hf
  have lf' := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full lf
  have read' q a b (qQ : M.mem q (e.map Q)) (qab : KPair_d M q a b) :
      Rd_entry_d q a (e.map h)∧Rd_entry_d q b (e.map l) := by
    obtain ⟨x,xq,rfl⟩ := (e.full Q q).mp qQ
    obtain ⟨a₀,aw,b₀,bk,code⟩ := (prod x).mp xq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qab (image_kpair_l e.map e.full code)
    obtain ⟨ah,bl⟩ := read x a₀ b₀ xq code
    exact ⟨(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 ..).mp ah,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 ..).mp bl⟩
  obtain ⟨g,gf,fr,rr⟩ := cl_pair_word_l Z prod' hf' lf' read' ff rf
  have zip := td_zip_of_recode_l Z prod' hf' lf' read' gf fr rr
  have lower := (vp_numeric_anchor_pass Z top ff ((image_subset_iff_l e.map e.inj e.full).mpr d₀) dbits rbits).mpr ⟨old,anchor⟩
  have rootpass := (vp_numeric_root_pass Z top ff rowX').mpr root
  have upper := (vp_numeric_rank_pass Z top ff rf prod'
    ((image_subset_iff_l e.map e.inj e.full).mpr au) ((image_subset_iff_l e.map e.inj e.full).mpr qu)
    ((image_subset_iff_l e.map e.inj e.full).mpr ku) zip rbits).mpr strict
  let number := p.rules_m ++ [vpNumericDomainRule A D₀ A k p.dt p.one,
    vpNumericEdgeRule A w D₀ R₀ A k p.rt p.one,vpNumericRootRule A A k p.root row p.one]
  let rank := [vpNumericRankRule U w κ A k p.rt p.one]
  have eqp : p.rules_m.map (Af_rule.image_m e.map) = top.rules_m :=
    nr_program_image_l e.map w A k p.one p.dt p.rt p.X φ p.root p.tags
  have maps : number.map (Af_rule.image_m e.map) = top.rules_m ++
    [vpNumericDomainRule (e.map A) (e.map D₀) (e.map A) (e.map k) top.dt top.one,
     vpNumericEdgeRule (e.map A) (e.map w) (e.map D₀) (e.map R₀) (e.map A) (e.map k) top.rt top.one,
     vpNumericRootRule (e.map A) (e.map A) (e.map k) top.root (e.map row) top.one] := by
    simp only [number,List.map_append,List.map_cons,List.map_nil,eqp,vp_numeric_domain_image,
      vp_numeric_edge_image,vp_numeric_root_image]
    rfl
  have maps' : rank.map (Af_rule.image_m e.map) =
      [vpNumericRankRule (e.map U) (e.map w) (e.map κ) (e.map A) (e.map k) top.rt top.one] := by
    simp only [rank,List.map_cons,List.map_nil,vp_numeric_rank_image]
    rfl
  have pn : ∀r∈number.map (Af_rule.image_m e.map),¬r.reject_d f := by
    rw [maps]
    intro r rm
    rcases List.mem_append.mp rm with rm|rm
    · exact pass r rm
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at rm
      rcases rm with rfl|rfl|rfl
      · exact lower.1
      · exact lower.2
      · exact rootpass
  have pr : ∀r∈rank.map (Af_rule.image_m e.map),¬r.reject_d g := by
    rw [maps']
    intro r rm
    rcases List.mem_singleton.mp rm with rfl
    exact upper
  obtain ⟨f₀,g₀,ff₀,gf₀,rec₀,pass₀,rank₀⟩ := fixed_mixed_ordinal_query_down W Z e hw dc hf number rank
    (fn0_of_function_l K' gf) fr pn pr
  obtain ⟨D',R',d',dread,rread,truth'⟩ := p.read_l W ff₀
    (fun r rm=>pass₀ r (List.mem_append_left _ rm)) v vr
  have p₀ := pass₀ (vpNumericDomainRule A D₀ A k p.dt p.one) (List.mem_append_right _ (.head _))
  have p₁ := pass₀ (vpNumericEdgeRule A w D₀ R₀ A k p.rt p.one) (List.mem_append_right _ (.tail _ (.head _)))
  have p₂ := pass₀ (vpNumericRootRule A A k p.root row p.one) (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
  have p₃ := rank₀ (vpNumericRankRule U w κ A k p.rt p.one) (.head _)
  obtain ⟨ρ',rfn,rrec⟩ := ZF.fseq_compose_l I W lf (fn0_function_l K gf₀)
  have rf' := fn0_of_function_l K rfn
  have zip' := td_zip_of_recode_l W prod hf lf read (fn0_function_l K gf₀) rec₀ rrec
  obtain ⟨anch,edge⟩ := (vp_numeric_anchor_pass W p ff₀ d₀ dread rread).mp ⟨p₀,p₁⟩
  exact ⟨D',R',ρ',d',anch,edge,rf',(vp_numeric_rank_pass W p ff₀ rf' prod au qu ku zip' rread).mp p₃,
    truth'.mp ((vp_numeric_root_pass W p ff₀ rowX).mp p₂)⟩

#print axioms fixed_ranked_diagram_down
end UltimateL.RouteCol

