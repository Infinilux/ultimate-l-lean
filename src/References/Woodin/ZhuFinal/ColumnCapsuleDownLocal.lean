import ColumnCapsuleCollapse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

include W Z in
private theorem entry_down {F : N.Domain} {a b : M.Domain} (ab : Rd_entry_d a b (e.map F)) :
    ∃a₀ b₀,Rd_entry_d a₀ b₀ F∧e.map a₀=a∧e.map b₀=b := by
  obtain ⟨p,c,pF⟩ := ab
  obtain ⟨q,qF,rfl⟩ := (e.full F p).mp pF
  obtain ⟨a₀,b₀,pair,ax,by'⟩ := image_kpair_pull_l K Z.1 e.map e.inj e.full c
  exact ⟨a₀,b₀,⟨q,pair,qF⟩,ax,by'⟩

/-- Specialized native Shoenfield reflection for the exact countable
Ready/root capsule. The complete old transitive marker set survives
literally. We do not assume either ambient structure externally
well-founded or add any reals to the inner model. -/
theorem vp_fixed_hc_capsule_down (CW : N.Models ZFC)
    {w x T : N.Domain} (hw : N.IsOmega w) (dc : Dc_d I w)
    (allOrd : ∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    (tt : N.TransitiveSet T) (tc : N.CardinalLessOrEqual I T w)
    (wt : N.mem w T) (xt : N.mem x T)
    {B : M.Domain} (bt : M.TransitiveSet B) (bc : M.CardinalLessOrEqual J B (e.map w))
    (tb : M.MemberSubset (e.map T) B)
    (frame : VpCapsuleFrameAt (e.map w) B)
    (root : GhNativeRootDecoder (M:=M) B (e.map x) decode) :
    ∃C,N.TransitiveSet C∧HCActual (M:=N) w C∧N.MemberSubset T C∧N.mem w C∧N.mem x C∧
      VpCapsuleFrameAt w C∧GhNativeRootDecoder (M:=N) C x decode := by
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
  obtain ⟨b,xb⟩ := (gf.2.1 x).mp xt
  have aw := gf.output_mem_of_pairMember wa
  have bw := gf.output_mem_of_pairMember xb
  have gi' := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K') e.map e.inj e.full gi
  have d' := kq_digits_image_l W Z e.map e.inj e.full digits
  have entry a b F := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1 a b F
  have oldtag a b (ab : Rd_entry_d a b (e.map G)) :
      ∃c,Np_d J (e.map NP) (e.map o) c b := by
    obtain ⟨a₀,b₀,ab₀,rfl,rfl⟩ := entry_down W Z e ab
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
      obtain ⟨s₀,k₀,sk₀,rfl,rfl⟩ := entry_down W Z e sk
      exact e.mem.mpr ((dom₀ k₀).mpr ⟨s₀,sk₀⟩)
  have oldD : M.MemberSubset (e.map D₀) D := fun k kd=>by
    obtain ⟨s,sk⟩ := (eDom k).mp kd
    exact (iso.function.bound_l ((rev s k).mp ((keep s k (gi'.1.input_mem_of_pairMember sk)).mpr sk))).1
  have eEdge i j : Rd_entry_d i j (e.map R₀)↔
      ∃s t,Rd_entry_d s i (e.map G)∧Rd_entry_d t j (e.map G)∧M.mem s t := by
    constructor
    · intro ij
      obtain ⟨i₀,j₀,ij₀,rfl,rfl⟩ := entry_down W Z e ij
      obtain ⟨s,t,si,tj,st⟩ := (edge₀ i₀ j₀).mp ij₀
      exact ⟨e.map s,e.map t,(entry s i₀ G).mp si,(entry t j₀ G).mp tj,e.mem.mpr st⟩
    · rintro ⟨s,t,si,tj,st⟩
      obtain ⟨s₀,i₀,si₀,rfl,rfl⟩ := entry_down W Z e si
      obtain ⟨t₀,j₀,tj₀,rfl,rfl⟩ := entry_down W Z e tj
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
  obtain ⟨κ,ρ,ok,rf,rank⟩ := vp_numbered_rank Z (image_omega_kp_l e.map e.inj e.full W K' hw) dw iso bound
  obtain ⟨κ₀,ok₀,eqκ⟩ := allOrd κ ok
  subst κ
  let φ := nr_compile_m vp_capsule_m vp_capsule_closed
  obtain ⟨c⟩ := kq_num_domain_l CW hw digits 2
  obtain ⟨p⟩ := kq_num_program_l W c hw φ
  let v : Rt_env w 2 := Fin.lastCases ⟨p.zero,p.zw⟩ (fun i=>[⟨a,aw⟩,⟨b,bw⟩].get i)
  obtain ⟨row,rowX,vr⟩ := p.grid.row_exists_l I.total v
  let η : Rt_env (e.map w) 2 := fun i=>⟨e.map (v i).val,e.mem.mpr (v i).property⟩
  have raw : Rr_denote_d J D R vp_capsule_m (fun i=>[e.map a,e.map b].get i) := by
    have a' := (rev (e.map w) (e.map a)).mp ((keep (e.map w) (e.map a) (e.mem.mpr wt)).mpr ((entry w a G).mp wa))
    have b' := (rev (e.map x) (e.map b)).mp ((keep (e.map x) (e.map b) (e.mem.mpr xt)).mpr ((entry x b G).mp xb))
    exact (vp_capsule_iso_truth Z iso a' b').mpr ⟨frame,root⟩
  have envEq : (fun i=>(η i.castSucc).val)=(fun i=>[e.map a,e.map b].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  have truth : nr_eval_d (e.map w) D R φ η := by
    change φ.denote _ _ _ (fun i=>(η i.castSucc).val)
    exact Eq.mp (congrArg (φ.denote (fun x=>M.mem x (e.map w)) (fun x=>M.mem x D) (fun x y=>Rd_entry_d x y R)) envEq.symm)
      ((nr_compile_sat_l J dw vp_capsule_m vp_capsule_closed _).mpr raw)
  obtain ⟨D',R',ρ',ds',old',anchor',rf',strict',truth'⟩ :=
    fixed_ranked_diagram_down W Z e p hw dc d₀ v rowX vr dw oldD anchor rf rank truth
  have envEq' : (fun i=>(v i.castSucc).val)=(fun i=>[a,b].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))
  have raw' : Rr_denote_d I D' R' vp_capsule_m (fun i=>[a,b].get i) := by
    change φ.denote _ _ _ (fun i=>(v i.castSucc).val) at truth'
    exact (nr_compile_sat_l I ds' vp_capsule_m vp_capsule_closed _).mp
      (Eq.mp (congrArg (φ.denote (fun x=>N.mem x w) (fun x=>N.mem x D') (fun x y=>Rd_entry_d x y R')) envEq') truth')
  exact vp_capsule_ranked_collapse W hw ds' ok₀ rf' strict' gi tt dom₀ edge₀ old' anchor' wa xb raw'

#print axioms vp_fixed_hc_capsule_down
end UltimateL.RouteCol

