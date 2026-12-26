import ColumnHcGeneralCollapseN
import UBEffectiveBoundedNumberedRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

include W Z in
private theorem entry_down_at {F : N.Domain} {a b : M.Domain} (ab : Rd_entry_d a b (e.map F)) :
    ∃a₀ b₀,Rd_entry_d a₀ b₀ F∧e.map a₀=a∧e.map b₀=b := by
  obtain ⟨p,c,pF⟩ := ab
  obtain ⟨q,qF,rfl⟩ := (e.full F p).mp pF
  obtain ⟨a₀,b₀,pair,ax,by'⟩ := image_kpair_pull_l K Z.1 e.map e.inj e.full c
  exact ⟨a₀,b₀,⟨q,pair,qF⟩,ax,by'⟩

/-- Native fixed-alphabet HC query reflection; the actual outer witness is rank bounded by the same old ordinal, so no all-ordinal premise. -/
theorem vp_hc_formula_down_at (CW : N.Models ZFC)
    {w T : N.Domain} (hw : N.IsOmega w) (dc : Dc_d I w)
    {κ:N.Domain}(ok₀:N.IsOrdinal κ)(wκ:N.mem w κ)
    (tt : N.TransitiveSet T) (tc : N.CardinalLessOrEqual I T w)
    (wt : N.mem w T) {n:Nat} {params:Fin (n+1)→N.Domain} (pt:∀i,N.mem (params i) T)
    {B : M.Domain} (bt : M.TransitiveSet B) (bc : M.CardinalLessOrEqual J B (e.map w))
    (tb : M.MemberSubset (e.map T) B)
    {V:M.Domain}(rankV:V_d J (e.map κ) V)(subV:M.MemberSubset B V)
    {ψ:Formula 1 (n+1)} (cl:ψ.FreeClosed)
    (yes:Formula.satisfies (⟨fun i=>⟨e.map (params i),tb _ (e.mem.mpr (pt i))⟩,
      fun _=>⟨e.map w,tb _ (e.mem.mpr wt)⟩⟩ :
      Env (rt_model_l B ⟨⟨e.map w,tb _ (e.mem.mpr wt)⟩⟩) (n+1)) ψ) :
    ∃ C,N.TransitiveSet C∧HCActual (M:=N) w C∧N.MemberSubset T C∧
      ∃(wc:N.mem w C) (vp:∀i,N.mem (params i) C),
        Formula.satisfies (⟨fun i=>⟨params i,vp i⟩,fun _=>⟨w,wc⟩⟩ :
          Env (rt_model_l C ⟨⟨w,wc⟩⟩) (n+1)) ψ := by
  let ψ' : Formula 1 (n+1) := .conj ψ (gh_raw_congr_m.bind (fun _=>.bound 0))
  have cl' : ψ'.FreeClosed := ⟨cl,(Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _=>rfl) _).mpr gh_raw_congr_closed⟩
  have wb : M.mem (e.map w) B := tb _ (e.mem.mpr wt)
  let E:= rt_model_l B ⟨⟨e.map w,wb⟩⟩
  let ξ : Env E (n+1):=⟨fun i=>⟨e.map (params i),tb _ (e.mem.mpr (pt i))⟩,fun _=>⟨e.map w,wb⟩⟩
  have cong : Formula.satisfies (⟨fun _=>ξ.bound 0,fun _=>ξ.bound 0⟩ : Env E 1) gh_raw_congr_m := by
    apply (gh_raw_congr_read (ξ.bound 0)).mpr
    intro a b eq o ao
    exact ((rt_model_ext_l Z.1 bt _).eq_of_same_members a b eq) ▸ ao
  have yes' : Formula.satisfies ξ ψ' := by
    simp only [ψ',Formula.satisfies_conj_iff, Formula.satisfies_bind_closed_l ⟨gh_raw_congr_m,gh_raw_congr_closed⟩ ξ (.bound 0) (fun _=>.bound 0)]
    exact ⟨yes,cong⟩
  obtain ⟨NP,digits⟩ := npair_exists_l I W hw
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨u,suc,uw⟩ := hw.1.2 o ow
  have ne : o≠u := fun eq=>oe o (eq.symm ▸ suc.predecessor_mem)
  obtain ⟨q,qi⟩ := tc
  obtain ⟨j,ji,jread⟩ := vp_digit_tag W digits ow
  obtain ⟨G,gf,comp⟩ := ZF.fseq_compose_l I W ji.1 qi.1
  have gi : N.IsSetInjectionFromTo I G T w := ⟨gf,fun a b c ac bc=>by
    obtain ⟨s,as',sc⟩ := (comp.2 a c).mp ac
    obtain ⟨t,bt',tc'⟩ := (comp.2 b c).mp bc
    exact qi.2 a b s as' ((ji.2 s t c sc tc').symm ▸ bt')⟩
  have tag a b (ab : Rd_entry_d a b G) : ∃c,Np_d I NP o c b := by
    obtain ⟨c,_,cb⟩ := (comp.2 a b).mp ab
    exact ⟨c,(jread c b).mp cb⟩
  obtain ⟨D₀,R₀,g₀,d₀,iso₀,rev₀,edge₀⟩ := vp_injection_diagram W tt gi
  have dom₀ i : N.mem i D₀↔∃a,Rd_entry_d a i G := by
    refine ⟨?_,fun ⟨a,ai⟩=>(iso₀.function.bound_l ((rev₀ a i).mp ai)).1⟩
    intro id
    obtain ⟨a,_,ia⟩ := iso₀.function.2.1 i id
    exact ⟨a,(rev₀ a i).mpr ia⟩
  obtain ⟨a,wa⟩ := (gf.2.1 w).mp wt
  have pnames i := (gf.2.1 (params i)).mp (pt i)
  let labels : Fin (n+1)→N.Domain := fun i=>Classical.choose (pnames i)
  have named i : Rd_entry_d (params i) (labels i) G:=Classical.choose_spec (pnames i)
  have aw := gf.output_mem_of_pairMember wa
  have bw i := gf.output_mem_of_pairMember (named i)
  have gi' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full gi
  have d' := kq_digits_image_l W Z e.map e.inj e.full digits
  have entry a b F := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 a b F
  have oldtag a b (ab : Rd_entry_d a b (e.map G)) :
      ∃c,Np_d J (e.map NP) (e.map o) c b := by
    obtain ⟨a₀,b₀,ab₀,rfl,rfl⟩ := entry_down_at W Z e ab
    obtain ⟨c,p,pc,pNP⟩ := tag a₀ b₀ ab₀
    exact ⟨e.map c,e.map p,image_kpair_l e.map e.full pc,(entry p b₀ NP).mp pNP⟩
  obtain ⟨i,ii⟩ := bc
  obtain ⟨F,fi,keep⟩ := vp_extend_injection Z d' (e.mem.mpr ow) (e.mem.mpr uw) (fun h=>ne (e.inj h))
    tb gi' oldtag ii
  obtain ⟨D,R,g,dw,iso,rev,edge⟩ := vp_injection_diagram Z bt fi
  have eDom k : M.mem k (e.map D₀)↔∃z,Rd_entry_d z k (e.map G) := by
    constructor
    · intro kd
      obtain ⟨i,id,rfl⟩ := (e.full D₀ k).mp kd
      obtain ⟨s,si⟩ := (dom₀ i).mp id
      exact ⟨e.map s,(entry s i G).mp si⟩
    · rintro ⟨s,sk⟩
      obtain ⟨s₀,k₀,sk₀,rfl,rfl⟩ := entry_down_at W Z e sk
      exact e.mem.mpr ((dom₀ k₀).mpr ⟨s₀,sk₀⟩)
  have oldD : M.MemberSubset (e.map D₀) D := fun k kd=>by
    obtain ⟨s,sk⟩ := (eDom k).mp kd
    exact (iso.function.bound_l ((rev s k).mp ((keep s k (gi'.1.input_mem_of_pairMember sk)).mpr sk))).1
  have eEdge i j : Rd_entry_d i j (e.map R₀)↔
      ∃s t,Rd_entry_d s i (e.map G)∧Rd_entry_d t j (e.map G)∧M.mem s t := by
    constructor
    · intro ij
      obtain ⟨i₀,j₀,ij₀,rfl,rfl⟩ := entry_down_at W Z e ij
      obtain ⟨s,t,si,tj,st⟩ := (edge₀ i₀ j₀).mp ij₀
      exact ⟨e.map s,e.map t,(entry s i₀ G).mp si,(entry t j₀ G).mp tj,e.mem.mpr st⟩
    · rintro ⟨s,t,si,tj,st⟩
      obtain ⟨s₀,i₀,si₀,rfl,rfl⟩ := entry_down_at W Z e si
      obtain ⟨t₀,j₀,tj₀,rfl,rfl⟩ := entry_down_at W Z e tj
      exact (entry i₀ j₀ R₀).mp ((edge₀ i₀ j₀).mpr ⟨s₀,t₀,si₀,tj₀,e.mem.mp st⟩)
  have tr' := image_transitive_l e.map e.full tt
  have anchor i j (_iw : M.mem i (e.map w)) (jd : M.mem j (e.map D₀)) :
      Rd_entry_d i j R↔Rd_entry_d i j (e.map R₀) := by
    refine (edge i j).trans (Iff.trans ?_ (eEdge i j).symm)
    constructor
    · rintro ⟨s,t,si,tj,st⟩
      obtain ⟨t₀,tj₀⟩ := (eDom j).mp jd
      have tT := gi'.1.input_mem_of_pairMember tj₀
      have eq := fi.2 t t₀ j tj ((keep t₀ j tT).mpr tj₀)
      have tT' := eq.symm ▸ tT
      have sT := tr' t tT' s st
      exact ⟨s,t,(keep s i sT).mp si,(keep t j tT').mp tj,st⟩
    · rintro ⟨s,t,si,tj,st⟩
      exact ⟨s,t,(keep s i (gi'.1.input_mem_of_pairMember si)).mpr si,
        (keep t j (gi'.1.input_mem_of_pairMember tj)).mpr tj,st⟩
  have bound i j (ij : Rd_entry_d i j R) : M.mem i D∧M.mem j D := by
    obtain ⟨s,t,si,tj,_⟩ := (edge i j).mp ij
    exact ⟨(iso.function.bound_l ((rev s i).mp si)).1,(iso.function.bound_l ((rev t j).mp tj)).1⟩
  obtain ⟨ρ,rf,rank⟩ := vp_numbered_rank_at Z (image_omega_kp_l e.map e.inj e.full W K' hw)
    rankV (e.mem.mpr wκ) subV dw iso bound
  let φ := nr_compile_m ψ' cl'
  obtain ⟨c⟩ := kq_num_domain_l CW hw digits (n+1)
  obtain ⟨p⟩ := kq_num_program_l W c hw φ
  let v : Rt_env w (n+1) := Fin.lastCases ⟨p.zero,p.zw⟩ (fun i=>⟨labels i,bw i⟩)
  obtain ⟨row,rowX,vr⟩ := p.grid.row_exists_l I.total v
  let η : Rt_env (e.map w) (n+1) := fun i=>⟨e.map (v i).val,e.mem.mpr (v i).property⟩
  have raw : Rr_denote_d J D R ψ' (fun i=>e.map (labels i)) := by
    have a' := (rev (e.map w) (e.map a)).mp ((keep (e.map w) (e.map a) (e.mem.mpr wt)).mpr ((entry w a G).mp wa))
    have b' i := (rev (e.map (params i)) (e.map (labels i))).mp
      ((keep (e.map (params i)) (e.map (labels i)) (e.mem.mpr (pt i))).mpr ((entry (params i) (labels i) G).mp (named i)))
    exact (vp_general_iso_truthN Z iso a' b' cl').mpr yes'
  have envEq : (fun i=>(η i.castSucc).val)=(fun i=>e.map (labels i)) := by
    funext i
    simp [η,v]
  have truth : nr_eval_d (e.map w) D R φ η := by
    change φ.denote _ _ _ (fun i=>(η i.castSucc).val)
    exact Eq.mp (congrArg (φ.denote (fun x=>M.mem x (e.map w)) (fun x=>M.mem x D) (fun x y=>Rd_entry_d x y R)) envEq.symm)
      ((nr_compile_sat_l J dw ψ' cl' _).mpr raw)
  obtain ⟨D',R',ρ',ds',old',anchor',rf',strict',truth'⟩ :=
    fixed_ranked_diagram_down W Z e p hw dc d₀ v rowX vr dw oldD anchor rf rank truth
  have envEq' : (fun i=>(v i.castSucc).val)=labels := by
    funext i
    simp [v]
  have raw' : Rr_denote_d I D' R' ψ' labels := by
    change φ.denote _ _ _ (fun i=>(v i.castSucc).val) at truth'
    exact (nr_compile_sat_l I ds' ψ' cl' _).mp
      (Eq.mp (congrArg (φ.denote (fun x=>N.mem x w) (fun x=>N.mem x D') (fun x y=>Rd_entry_d x y R')) envEq') truth')
  exact vp_general_ranked_collapseN W hw ds' ok₀ rf' strict' gi tt dom₀ edge₀ old' anchor' wa named cl raw'.1 ((vp_raw_congr_relation W (x:=labels 0)).mp raw'.2)

#print axioms vp_hc_formula_down_at
end UltimateL.RouteCol


