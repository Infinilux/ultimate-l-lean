import UltimateL_WoodinIssue30Path

/-!
# Issue 30: the address at the pointed real

The only syntactic input here is again the oracle finite-run relation
τ(e,i,s,b). The generated address is total as a real-valued graph
when it exists. It need not exist at every integer. At a genuine filter
this is exactly the reading at its unique generic real.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable (τ : UnarySchema 3)

set_predicate Issue30Output / issue30Output_m (w L h e y) in M using I, Z.1 :=
  ⟪e ∈ w ∧ Formula.satisfies_isFunctionFromTo_iff(y,w,w) ∧
    ∀ i ∈ w, ∀ b ∈ w, entry_sat_l(i,b,y) ↔ Issue30Run[τ] (L,h,e,i,b)⟫

set_predicate Issue30Address / issue30Address_m (H e y) in M using Z, I, Z.1 :=
  ⟪∃ w L h, Formula.satisfies_isOmega_iff(w) ∧ Fseq_space_d(w,w,L) ∧
    Issue30Path(w,L,H,h) ∧ Issue30Output[τ] (w,L,h,e,y)⟫

noncomputable def issue30AddressSchema : UnarySchema 2 :=
  ⟨Definitional.ClosedFormula.of_open
    (issue30Address_m τ (.bound 1) (.bound 2) .newest)
    (issue30Address_m_freeClosed _ _ _ _ rfl rfl rfl)⟩

theorem issue30_address_denote {w L H h : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (path : Issue30Path Z w L H h)
    (only : ∀ k, Issue30Path Z w L H k → h = k) (e y : M.Domain) :
    Issue30Addr (issue30AddressSchema τ) H e y ↔ Issue30Output Z τ w L h e y := by
  simp only [Issue30Addr,issue30AddressSchema,schema_eval,issue30Address_sat_l Z τ]
  change Issue30Address Z τ H e y ↔ _
  constructor
  · rintro ⟨v,S,k,hv,fs,pk,out⟩
    obtain rfl := hw.eq_l Z.1 hv
    obtain rfl := Z.1.eq_of_same_members L S (fun t => (space t).trans (fs t).symm)
    obtain rfl := only k pk
    exact out
  · exact fun hit => ⟨w,L,h,hw,space,path,hit⟩

theorem issue30_output_unique {w L h e x y : M.Domain}
    (one : Issue30Output Z τ w L h e x) (two : Issue30Output Z τ w L h e y) : x = y := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 one.2.1.1.1 two.2.1.1.1
  intro i b
  constructor
  · intro v
    have iw := one.2.1.input_mem_of_pairMember v
    have bw := one.2.1.output_mem_of_pairMember v
    exact (two.2.2 i iw b bw).mpr ((one.2.2 i iw b bw).mp v)
  · intro v
    have iw := two.2.1.input_mem_of_pairMember v
    have bw := two.2.1.output_mem_of_pairMember v
    exact (one.2.2 i iw b bw).mpr ((two.2.2 i iw b bw).mp v)

/- A uniform program on the OLD branches of one condition. -/
set_predicate Issue30Uniform / issue30Uniform_m (w L p e y) in M using Z, I, Z.1 :=
  ⟪e ∈ w ∧ ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
    Branch_d(L,p,h) → Issue30Output[τ] (w,L,h,e,y)⟫

theorem issue30_meets_uniform {w L P V y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (ord : Issue30Order (issue30PointedSchema τ) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G)
    (dense : ∀ p, M.mem p P → ∃ q e, M.mem q P ∧ M.MemberSubset q p ∧
      Issue30Uniform Z τ w L q e y) :
    ∃ q e, G q ∧ Issue30Uniform Z τ w L q e y := by
  obtain ⟨_,edges⟩ := issue30_order_reads Z hw space ord
  obtainₛ D, hd := ⟪q ∈ P | ∃ e, Issue30Uniform[τ] (w,L,q,e,y)⟫
  obtain ⟨p,gp⟩ := gen.inhabited
  have d : Dense_d M P V P (fun q => M.mem q D) p := by
    intro q hq
    obtain ⟨r,e,rp,rq,u⟩ := dense q hq.1
    exact ⟨r,⟨rp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ rp),
      (edges r q).mpr ⟨rp,hq.1,rq⟩⟩,(hd r).mpr ⟨rp,e,u⟩⟩
  obtain ⟨q,gq,qd⟩ := gen.meets p gp D d
  obtain ⟨_,e,u⟩ := (hd q).mp qd
  exact ⟨q,e,gq,u⟩


/- The positive direction needs only a dense request at one digit;
the negative direction uses an old branch through the finite witness. -/
theorem issue30_forces_digit {w L P V p e y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (ord : Issue30Order (issue30PointedSchema τ) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p)
    (program : Issue30Uniform Z τ w L p e y)
    {i b : M.Domain} (iw : M.mem i w) (bw : M.mem b w) :
    (Entry_d M i b y → ∃ q s, G q ∧ Issue30Stem (M:=M) q s ∧ Issue30Label τ e i s b) ∧
    (∀ s, M.mem s p → Issue30Label τ e i s b → Entry_d M i b y) := by
  obtain ⟨read,edges⟩ := issue30_order_reads Z hw space ord
  constructor
  · intro val
    obtainₛ D, hd := ⟪q ∈ P | ∃ s, Issue30Stem(q,s) ∧ issue30Label_sat_l[τ] (e,i,s,b)⟫
    have dense : Dense_d M P V P (fun q => M.mem q D) p := by
      intro q hq
      have sub := ((edges q p).mp hq.2.2).2.2
      have ptr := (read q).mp hq.1
      obtain ⟨t,tq⟩ := ptr.1.2.1
      obtain ⟨h,_,fh,_,bh,_⟩ := ptr.1.2.2 t tq
      have out := program.2 h fh (fun u ul uh => sub u (bh u ul uh))
      obtain ⟨s,sl,sh,hit⟩ := (out.2.2 i iw b bw).mp val
      have sq := bh s sl sh
      obtain ⟨r,pr,cut⟩ := issue30_pointed_cone Z hw space ptr sq
      have rp := (read r).mpr pr
      have rr := (edges r q).mpr ⟨rp,hq.1,fun u hu => ((cut u).mp hu).1⟩
      exact ⟨r,⟨rp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ rp),rr⟩,
        (hd r).mpr ⟨rp,s,⟨(cut s).mpr ⟨sq,.inl (fun _ x => x)⟩,fun u hu => ((cut u).mp hu).2⟩,hit⟩⟩
    obtain ⟨q,gq,qd⟩ := gen.meets p gp D dense
    obtain ⟨_,s,st,hit⟩ := (hd q).mp qd
    exact ⟨q,s,gq,st,hit⟩
  · intro s sp hit
    have ptr := (read p).mp (gen.proper p gp).1
    obtain ⟨h,_,fh,_,bh,_,sh,_⟩ := ptr.1.2.2 s sp
    exact ((program.2 h fh bh).2.2 i iw b bw).mpr ⟨s,ptr.1.1.1 s sp,sh,hit⟩

#print axioms issue30_address_denote
#print axioms issue30_output_unique
#print axioms issue30_meets_uniform
#print axioms issue30_forces_digit
end UltimateL.Intro.WeakCollapse
