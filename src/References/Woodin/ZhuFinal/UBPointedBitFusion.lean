import UBPointedBitPath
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
set_option maxHeartbeats 2200000

set_predicate VpChainLength / vpChainLength_m (w C n) in M :=
  ⟪∀ b m,rd_entry0_sat_l(n,b,C) → fn0_sat_l(m,w,b) → n ⊆ m⟫

theorem vp_chain_length {w A P U L H C : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w A) (np : Npair_d J w P)
    (split : Split_d J w A P U L H) (cf : M.IsSetFunctionFromTo J C w U)
    (step : ∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
      Rd_entry_d b c L ∨ Rd_entry_d b c H) :
    ∀ n,M.mem n w → ∀ b m,Rd_entry_d n b C → M.IsSetFunctionFromTo J b m w → M.MemberSubset n m := by
  have all : ∀ n,M.mem n w → VpChainLength (M:=M) w C n := by
    apply hw.induction (fun n=>VpChainLength (M:=M) w C n)
    · obtainₛ D,dr := ⟪n ∈ w | VpChainLength(w,C,n)⟫
      exact ⟨D,dr⟩
    · exact fun z ze _ _ _ _ i iz=>(ze i iz).elim
    · intro n nw ih j sj b m jb bf
      have bff := fn0_function_l K bf
      obtain ⟨c,cu,nc⟩ := cf.2.2 n nw
      obtain ⟨k,kw,ck⟩ := (space c).mp (split.1 c cu)
      obtain ⟨m',m'w,bf'⟩ := (space b).mp (split.1 b (cf.output_mem_of_pairMember jb))
      have eq := bff.2.1.eq Z.1 bf'.2.1
      subst m'
      have km := split_grow_l J Z hw np split kw m'w ck bff (step n j c b sj nc jb)
      have nk := ih c k nc (fn0_of_function_l K ck)
      have nm : M.mem n m := by
        rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem kw) with eq|lt|gt
        · exact eq.symm ▸ km
        · exact (hw.members_areOrdinals K m m'w).transitive k km n lt
        · exact (KP.mem_irrefl_d K k (nk k gt)).elim
      exact fun i ij=>((sj i).mp ij).elim
        (fun in'=>(hw.members_areOrdinals K m m'w).transitive k km i (nk i in'))
        (fun eq=>(Z.1.eq_of_same_members _ _ eq).symm ▸ nm)
  exact fun n nw b m nb bf=>all n nw b m nb (fn0_of_function_l K bf)

/-- Fusion of an actual chain whose split choice may depend on its
stage, rather than on a fixed map on the tree. -/
theorem vp_chain_fusion {w A P U L H C : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d J w w A) (np : Npair_d J w P)
    (split : Split_d J w A P U L H) (cf : M.IsSetFunctionFromTo J C w U)
    (step : ∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
      Rd_entry_d b c L ∨ Rd_entry_d b c H) :
    ∃ f,M.IsSetFunctionFromTo J f w w ∧ Cc_union_d J C f ∧
      ∀ s,M.mem s A → M.MemberSubset s f → ∃ n b,Rd_entry_d n b C ∧ M.MemberSubset s b := by
  have len := vp_chain_length Z hw space np split cf step
  have inc := ZF.cc_increasing_of_successor_l J Z hw cf (fun i j b c ij ib jc=>
    split_extend_l J split (step i j b c ij ib jc))
  obtain ⟨V,vr⟩ := ZF.exists_range_of_setFunction Z J cf.1 cf.2.1
  obtain ⟨f,fr⟩ := KP.exists_union K V
  have union : Cc_union_d J C f := fun p=>(fr p).trans
    ⟨fun ⟨b,bV,pb⟩=>((vr b).mp bV).elim fun n nb=>⟨n,b,nb,pb⟩,
     fun ⟨n,b,nb,pb⟩=>⟨b,(vr b).mpr ⟨n,nb⟩,pb⟩⟩
  have sub {n b} (nb : Rd_entry_d n b C) : M.MemberSubset b f := fun p pb=>(union p).mpr ⟨n,b,nb,pb⟩
  have nodes {n b} (nb : Rd_entry_d n b C) := (space b).mp (split.1 b (cf.output_mem_of_pairMember nb))
  have pair i v : Rd_entry_d i v f ↔ ∃ n b,Rd_entry_d n b C ∧ Rd_entry_d i v b :=
    ⟨fun ⟨p,pp,pf⟩=>((union p).mp pf).elim fun n h=>h.elim fun b h=>⟨n,b,h.1,p,pp,h.2⟩,
      fun ⟨n,b,nb,p,pp,pb⟩=>⟨p,pp,sub nb p pb⟩⟩
  have total i (iw : M.mem i w) : ∃ v,M.mem v w ∧ Rd_entry_d i v f := by
    obtain ⟨n,sn,nw⟩ := hw.1.2 i iw
    obtain ⟨b,_,nb⟩ := cf.2.2 n nw
    obtain ⟨m,_,bf⟩ := nodes nb
    obtain ⟨v,vw,iv⟩ := bf.2.2 i (len n nw b m nb bf i sn.predecessor_mem)
    exact ⟨v,vw,(pair i v).mpr ⟨n,b,nb,iv⟩⟩
  have ff : M.IsSetFunctionFromTo J f w w := by
    refine ⟨⟨fun p pf=>((union p).mp pf).elim fun n h=>h.elim fun b h=>
      (nodes h.1).elim fun m h'=>h'.2.1.1 p h.2,?_⟩,fun i=>⟨fun iw=>(total i iw).imp fun _ h=>h.2,?_⟩,total⟩
    · intro i v u iv iu
      obtain ⟨n,b,nb,iv⟩ := (pair i v).mp iv
      obtain ⟨m,c,mc,iu⟩ := (pair i u).mp iu
      obtain ⟨_,_,bf⟩ := nodes nb
      obtain ⟨_,_,cf'⟩ := nodes mc
      have lift {b c} (h : M.MemberSubset b c) {v} (hv : Rd_entry_d i v b) : Rd_entry_d i v c :=
        hv.elim fun p hp=>⟨p,hp.1,h p hp.2⟩
      rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem (cf.input_mem_of_pairMember nb)) ((hw.isOrdinal K).mem (cf.input_mem_of_pairMember mc)) with eq|lt|gt
      · have bc := cf.1.2 m b c (eq ▸ nb) mc
        exact cf'.1.2 i v u (bc ▸ iv) iu
      · exact cf'.1.2 i v u (lift (inc n m b c lt nb mc) iv) iu
      · exact bf.1.2 i v u iv (lift (inc m n c b gt mc nb) iu)
    · rintro ⟨v,iv⟩
      obtain ⟨n,b,nb,iv⟩ := (pair i v).mp iv
      obtain ⟨m,mw,bf⟩ := nodes nb
      exact (hw.isOrdinal K).transitive m mw i (bf.input_mem_of_pairMember iv)
  refine ⟨f,ff,union,fun s sa sf=>?_⟩
  obtain ⟨n,nw,snf⟩ := (space s).mp sa
  obtain ⟨b,_,nb⟩ := cf.2.2 n nw
  obtain ⟨m,_,bm⟩ := nodes nb
  exact ⟨n,b,nb,ds_prefix_mono_l J snf bm.1 ((ds_restrict_iff_l J snf ff.1).mpr sf)
    ((ds_restrict_iff_l J bm ff.1).mpr (sub nb)) (len n nw b m nb bm)⟩

#print axioms vp_chain_fusion
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
