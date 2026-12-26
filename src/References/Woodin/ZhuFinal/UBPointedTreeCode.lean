import UBPositiveGenericBranch
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpTreeBit / vpTreeBit_m (T idx n) in M :=
  ⟪∃ s ∈ T,rd_entry0_sat_l(s,n,idx)⟫
structure VpRealTreeCode (w T idx z o c : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo J c w w
  binary : ∀ n v,Rd_entry_d n v c → v=z ∨ v=o
  read : ∀ n,M.mem n w → (Rd_entry_d n o c ↔ VpTreeBit (M:=M) T idx n)

theorem vp_tree_code_exists {w T idx z o : M.Domain}
    (zw : M.mem z w) (ow : M.mem o w) (ne : z≠o) :
    ∃ c,VpRealTreeCode Z w T idx z o c := by
  obtainₛ (point) c,cf,cr := ⟪n ∈ w ↦ v ∈ w |
    (VpTreeBit(T,idx,n) ∧ v = o) ∨ (¬ VpTreeBit(T,idx,n) ∧ v = z)⟫ using J
  case value =>
    intro n nw
    by_cases h : VpTreeBit (M:=M) T idx n
    · exact ⟨o,ow,.inl ⟨h,rfl⟩,fun v hv=>hv.elim
        (fun hv=>hv.2.symm) (fun hv=>(hv.1 h).elim)⟩
    · exact ⟨z,zw,.inr ⟨h,rfl⟩,fun v hv=>hv.elim
        (fun hv=>(h hv.1).elim) (fun hv=>hv.2.symm)⟩
  refine ⟨c,cf,fun n v nv=>((cr n v).mp nv).2.elim
    (fun h=>.inr h.2) (fun h=>.inl h.2),?_⟩
  intro n nw
  exact ⟨fun nj=>((cr n o).mp nj).2.elim And.left
      (fun h=>(ne h.2.symm).elim),
    fun h=>(cr n o).mpr ⟨nw,.inl ⟨h,rfl⟩⟩⟩

theorem vp_tree_code_unique {w T idx z o c d : M.Domain}
    (ne : z≠o)
    (a : VpRealTreeCode Z w T idx z o c) (b : VpRealTreeCode Z w T idx z o d) : c=d := by
  have one {c d : M.Domain} (a : VpRealTreeCode Z w T idx z o c) (b : VpRealTreeCode Z w T idx z o d)
      i j (ij : Rd_entry_d i j c) : Rd_entry_d i j d := by
    have iw := a.fn.input_mem_of_pairMember ij
    rcases a.binary i j ij with eq|eq
    · subst j
      obtain ⟨v,vw,iv⟩ := b.fn.2.2 i iw
      rcases b.binary i v iv with eq|eq
      · exact eq ▸ iv
      · exact (ne (a.fn.1.2 i z o ij ((a.read i iw).mpr ((b.read i iw).mp (eq ▸ iv))))).elim
    · subst j
      exact (b.read i iw).mpr ((a.read i iw).mp ij)
  exact a.fn.1.1.eq_of_pairMember_iff Z.1 b.fn.1.1 fun i j=>⟨one a b i j,one b a i j⟩

variable {N : Structure.{0}} (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W

theorem vp_tree_code_image (e : FullMap N M) {w F T idx z o c : N.Domain}
    (idxf : N.IsSetFunctionFromTo I idx F w)
    (code : VpRealTreeCode W w T idx z o c) :
    VpRealTreeCode Z (e.map w) (e.map T) (e.map idx) (e.map z) (e.map o) (e.map c) := by
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  have ef := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full code.fn
  have eidx := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full idxf
  refine ⟨ef,?_,?_⟩
  · intro n v nv
    obtain ⟨n0,v0,nv0,rfl,rfl⟩ := (image_entries_l e.map e.full code.fn.1.1 n v).mp nv
    exact (code.binary n0 v0 nv0).imp (congrArg e.map) (congrArg e.map)
  · intro n nw
    obtain ⟨n0,n0w,rfl⟩ := (e.full w n).mp nw
    refine (ent n0 o c).symm.trans ((code.read n0 n0w).trans ⟨?_,?_⟩)
    · rintro ⟨s,st,sn⟩
      exact ⟨e.map s,e.mem.mpr st,(ent s n0 idx).mp sn⟩
    · rintro ⟨s,st,sn⟩
      obtain ⟨s0,st0,rfl⟩ := (e.full T s).mp st
      exact ⟨s0,st0,(ent s0 n0 idx).mpr sn⟩

/-- A tree on actual finite words has one real code which belongs to
exactly the same relative model L(S,y) as the tree itself, uniformly
in both S and y. The numbering is the native canonical natural
numbering, so no choice of an external enumeration is used. -/
theorem vp_tree_real_code {w R F T : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w F)
    (sub : M.MemberSubset T F) :
    ∃ c,M.mem c R ∧ ∀ S y,RelLe S T y ↔ RelLe S c y := by
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z real.1 space
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨o,so,ow⟩ := real.1.1.2 z zw
  have ne : z≠o := fun e=>ze z (e.symm ▸ so.predecessor_mem)
  obtain ⟨c,code⟩ := vp_tree_code_exists Z zw ow ne (T:=T) (idx:=idx)
  refine ⟨c,(real.2 c).mpr code.fn,?_⟩
  intro S y
  obtain ⟨A,seed⟩ := seed_exists Z S y
  let N := relativeModel Z A
  let W := la_model_zf_l A Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let w0 : N.Domain := ⟨w,la_ordinal_l A (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  let z0 : N.Domain := ⟨z,la_ordinal_l A (ZF.models_kpi_l Z) seed.transitive ((real.1.isOrdinal K).mem zw)⟩
  let o0 : N.Domain := ⟨o,la_ordinal_l A (ZF.models_kpi_l Z) seed.transitive ((real.1.isOrdinal K).mem ow)⟩
  have hw := la_omega_l A Z seed.transitive real.1
  have z0w : N.mem z0 w0 := zw
  have o0w : N.mem o0 w0 := ow
  have ne0 : z0≠o0 := fun e=>ne (congrArg Subtype.val e)
  obtain ⟨F0,F0space⟩ := ZF.fseq_space_exists_l I W hw w0
  have eF : e.map F0=F := Z.1.eq_of_same_members _ _ fun s=>
    (finite_natural_space_image Z W e hw F0space s).trans (space s).symm
  obtain ⟨idx0,num0⟩ := gs_number_exists_l I W hw F0space
  have idxBig : Gs_number_d J w F (e.map idx0) := eF ▸ num0.image_l W Z e.map e.inj e.full hw
  have ei := idxBig.unique_l J Z.1 num
  constructor
  · intro Ty
    let T0 : N.Domain := ⟨T,(rel_le_seed Z seed).mp Ty⟩
    obtain ⟨c0,code0⟩ := vp_tree_code_exists W z0w o0w ne0 (T:=T0) (idx:=idx0)
    have moved := vp_tree_code_image Z W e num0.function.1 code0
    have moved' : VpRealTreeCode Z w T idx z o (e.map c0) := ei ▸ moved
    have eq := vp_tree_code_unique Z ne moved' code
    exact (rel_le_seed Z seed).mpr (eq ▸ c0.property)
  · intro cy
    let c0 : N.Domain := ⟨c,(rel_le_seed Z seed).mp cy⟩
    obtainₛ T0,tr := ⟪s ∈ F0 | ∃ n ∈ w0,rd_entry0_sat_l(s,n,idx0) ∧ rd_entry0_sat_l(n,o0,c0)⟫ using I
    have ent i v f : Rd_entry_d i v f ↔ Rd_entry_d (e.map i) (e.map v) (e.map f) :=
      image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i v f
    have eq : e.map T0=T := by
      apply Z.1.eq_of_same_members
      intro s
      constructor
      · intro st
        obtain ⟨s0,s0t,rfl⟩ := (e.full T0 s).mp st
        obtain ⟨_,n,nw,sn,nc⟩ := (tr s0).mp s0t
        obtain ⟨u,ut,un⟩ := (code.read (e.map n) (e.mem.mpr nw)).mp ((ent n o0 c0).mp nc)
        have sn' : Rd_entry_d (e.map s0) (e.map n) idx := ei ▸ (ent s0 n idx0).mp sn
        exact (num.function.2 (e.map s0) u (e.map n) sn' un).symm ▸ ut
      · intro st
        obtain ⟨s0,sf,es⟩ := (e.full F0 s).mp (eF.symm ▸ sub s st)
        subst s
        obtain ⟨n,nw,sn⟩ := num0.function.1.2.2 s0 sf
        have sn' : Rd_entry_d (e.map s0) (e.map n) idx := ei ▸ (ent s0 n idx0).mp sn
        have nc := (code.read (e.map n) (e.mem.mpr nw)).mpr ⟨e.map s0,st,sn'⟩
        exact e.mem.mpr ((tr s0).mpr ⟨sf,n,nw,sn,(ent n o0 c0).mpr nc⟩)
    exact (rel_le_seed Z seed).mpr (eq ▸ T0.property)

#print axioms vp_tree_real_code
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
