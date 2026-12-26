import UBPointedBitBranch
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 2500000

set_predicate VpLeftBit / vpLeftBit_m (L C n) in M :=
  ⟪∃ m b c,KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(n,b,C) ∧ rd_entry0_sat_l(m,c,C) ∧ rd_entry0_sat_l(b,c,L)⟫

theorem vp_bit_exact_left {w A P U L H C x : M.Domain}
    (hw : M.IsOmega w) (np : Npair_d J w P)
    (split : Split_d J w A P U L H) (cf : M.IsSetFunctionFromTo J C w U)
    (step : ∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
        VpBitStep Z P x L H n b c) :
    ∀ n,M.mem n w → (VpLeftBit (M:=M) L C n ↔ VpBit Z P x n) := by
  intro n nw
  constructor
  · rintro ⟨m,b,c,sm,nb,mc,bc⟩
    rcases step n m b c sm nb mc with yes|no
    · exact yes.1
    · have pin := (split.2.2.2 b c c bc no.2).2.2
      exact ((pin_not_sub_l J np pin).1 (fun _ h=>h)).elim
  · intro bit
    obtain ⟨m,sm,mw⟩ := hw.1.2 n nw
    obtain ⟨b,_,nb⟩ := cf.2.2 n nw
    obtain ⟨c,_,mc⟩ := cf.2.2 m mw
    rcases step n m b c sm nb mc with yes|no
    · exact ⟨m,b,c,sm,nb,mc,yes.2⟩
    · exact (no.1 bit).elim

include Z W in
theorem vp_leftbit_image (e : FullMap N M) {w U L C n : N.Domain}
    (cf : N.IsSetFunctionFromTo I C w U) (nw : N.mem n w) :
    VpLeftBit (M:=N) L C n ↔ VpLeftBit (M:=M) (e.map L) (e.map C) (e.map n) := by
  -- Keep the existing public parameter for compatibility.
  have _ := nw
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  constructor
  · rintro ⟨m,b,c,sm,nb,mc,bc⟩
    exact ⟨e.map m,e.map b,e.map c,image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 sm,
      (ent n b C).mp nb,(ent m c C).mp mc,(ent b c L).mp bc⟩
  · rintro ⟨m,b,c,sm,nb,mc,bc⟩
    have eC := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full cf
    obtain ⟨m0,m0w,em⟩ := (e.full w m).mp (eC.input_mem_of_pairMember mc)
    obtain ⟨b0,b0u,eb⟩ := (e.full U b).mp (eC.output_mem_of_pairMember nb)
    obtain ⟨c0,c0u,ec⟩ := (e.full U c).mp (eC.output_mem_of_pairMember mc)
    subst m
    subst b
    subst c
    exact ⟨m0,b0,c0,(image_successor_iff_l K0 Z.1 e.map e.inj e.full).mpr sm,
      (ent n b0 C).mpr nb,(ent m0 c0 C).mpr mc,(ent b0 c0 L).mpr bc⟩

/-- If the output branch y and the literal split system are in a
full local model, the original real coded into the choices is in
that model. The exact path is reproduced by the local selector. -/
theorem vp_bit_decode_local (e : FullMap N M) {w A P U L H a y : N.Domain}
    {x C : M.Domain}
    (hw : N.IsOmega w) (np : Npair_d I w P)
    (space : Fseq_space_d I w w A) (split : Split_d I w A P U L H)
    (au : N.mem a U)
    (xf : M.IsSetFunctionFromTo J x (e.map w) (e.map w))
    (yf : M.IsSetFunction J (e.map y))
    (cf : M.IsSetFunctionFromTo J C (e.map w) (e.map U))
    (start : ∀ o,(∀ q,¬ M.mem q o)→Rd_entry_d o (e.map a) C)
    (step : ∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
      VpBitStep Z (e.map P) x (e.map L) (e.map H) n b c)
    (pre : ∀ n b,Rd_entry_d n b C → Pre_d J (e.map w) (e.map P) b (e.map y)) :
    ∃ x0 : N.Domain,e.map x0=x := by
  have ehw := image_omega_kp_l e.map e.inj e.full W K hw
  have np' := vp_npair_image Z W e np
  have split' := vp_split_image Z W e np split
  obtain ⟨S,sel⟩ := sel_exists_l I W split y
  obtain ⟨C0,c0f,c0s,c0step⟩ := ZFC.iterate_l I W hw sel.1 au
  have esel := vp_sel_image Z W e np space split sel
  have cit : It_d J (e.map w) (e.map U) (e.map S) (e.map a) C := by
    refine ⟨cf,start,?_⟩
    intro n m b c sm nb mc
    have child : Rd_entry_d b c (e.map L) ∨ Rd_entry_d b c (e.map H) :=
      (step n m b c sm nb mc).imp And.right And.right
    exact (esel.2 b c).mpr ⟨cf.output_mem_of_pairMember nb,
      ws_of_pre_l J Z.1 np' split' yf child (pre m c mc)⟩
  have c0it : It_d I w U S a C0 := ⟨c0f,c0s,c0step⟩
  have ecit := vp_it_image Z W e hw c0it
  have ecf := ecit.1
  have Ceq : e.map C0=C := by
    apply ecf.1.1.eq_of_pairMember_iff Z.1 cf.1.1
    intro n b
    constructor
    · intro nb
      obtain ⟨c,_,nc⟩ := cf.2.2 n (ecf.input_mem_of_pairMember nb)
      exact (iv_unique_l J Z ehw esel.1.1 ⟨e.map C0,ecit,nb⟩ ⟨C,cit,nc⟩).symm ▸ nc
    · intro nb
      obtain ⟨c,_,nc⟩ := ecf.2.2 n (cf.input_mem_of_pairMember nb)
      exact (iv_unique_l J Z ehw esel.1.1 ⟨e.map C0,ecit,nc⟩ ⟨C,cit,nb⟩) ▸ nc
  have bits n (nw : N.mem n w) : VpLeftBit (M:=N) L C0 n ↔ VpBit Z (e.map P) x (e.map n) :=
    (vp_leftbit_image Z W e c0f nw).trans (Ceq.symm ▸ vp_bit_exact_left Z ehw np' split' cf step (e.map n) (e.mem.mpr nw))
  have ent i a f : Rd_entry_d i a f ↔ Rd_entry_d (e.map i) (e.map a) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 i a f
  have npi {i j n : N.Domain} (h : Np_d I P i j n) : Np_d J (e.map P) (e.map i) (e.map j) (e.map n) := by
    obtain ⟨p,pp,pn⟩ := h
    exact ⟨e.map p,image_kpair_l e.map e.full pp,(ent p n P).mp pn⟩
  obtainₛ x0,x0rel,x0r := ⟪i,j ∈ w | ∃ n ∈ w,Np_d(P,i,j,n) ∧ VpLeftBit(L,C0,n)⟫ using I
  have xr : M.IsSetRelation J (e.map x0) := by
    intro p px
    obtain ⟨p0,p0x,rfl⟩ := (e.full x0 p).mp px
    obtain ⟨i,j,pp⟩ := x0rel.1 p0 p0x
    exact ⟨e.map i,e.map j,image_kpair_l e.map e.full pp⟩
  refine ⟨x0,?_⟩
  apply xr.eq_of_pairMember_iff Z.1 xf.1.1
  intro i j
  constructor
  · intro ij
    obtain ⟨i0,j0,ij0,rfl,rfl⟩ := (image_entries_l e.map e.full x0rel.1 i j).mp ij
    obtain ⟨_,_,n,nw,code,left⟩ := (x0r i0 j0).mp ij0
    obtain ⟨i',j',code',ij'⟩ := (bits n nw).mp left
    obtain ⟨ei,ej⟩ := np_injective_l J np' code' (npi code)
    exact ei ▸ ej ▸ ij'
  · intro ij
    obtain ⟨i0,iw,ei⟩ := (e.full w i).mp (xf.input_mem_of_pairMember ij)
    obtain ⟨j0,jw,ej⟩ := (e.full w j).mp (xf.output_mem_of_pairMember ij)
    subst i
    subst j
    obtain ⟨n,nw,code⟩ := np_total_l I np iw jw
    exact (ent i0 j0 x0).mp ((x0r i0 j0).mpr ⟨iw,jw,n,nw,code,
      (bits n nw).mpr ⟨e.map i0,e.map j0,npi code,ij⟩⟩)

#print axioms vp_bit_decode_local
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
