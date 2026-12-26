import ColumnVpPrikryStemRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_all_vote_regular {w F X U P L b τ α Y : M.Domain}
    (O : Cond_order_d M P L P)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (sub : M.MemberSubset Y α) :
    ∃D,PrikryDecisionSet Z w F X U D∧∀p,M.mem p D↔M.mem p P∧PrikryBitsDecided (M:=M) α P L b τ p Y := by
  obtainₛ D,dr := ⟪p∈P | PrikryBitsDecided(α,P,L,b,τ,p,Y)⟫
  refine ⟨D,⟨?_,?_⟩,dr⟩
  · intro p q pcond qd pq
    have pp := (pc p).mpr pcond
    obtain ⟨qp,dec⟩ := (dr q).mp qd
    have below : Below_d M P L P p q := ⟨pp,fun eq=>KP.mem_irrefl_d K P (eq ▸ pp),(order p q).mpr ⟨pp,qp,pq⟩⟩
    apply (dr p).mpr
    refine ⟨pp,sub,?_⟩
    intro i ia a ck
    have reg := regular_mem_l O a τ
    exact ⟨fun iy=>reg.1 q p qp below ((dec.2 i ia a ck).1 iy),
      fun ni=>(prikry_negmem_iff Z).mpr ((regular_neg_l O reg.1).1 q p qp below
        ((prikry_negmem_iff Z).mp ((dec.2 i ia a ck).2 ni)))⟩
  · intro p pcond dense
    have pp := (pc p).mpr pcond
    have pn := fun eq : p=P=>KP.mem_irrefl_d K P (eq ▸ pp)
    apply (dr p).mpr
    refine ⟨pp,sub,?_⟩
    intro i ia a ck
    have reg := regular_mem_l O a τ
    have loc (r : M.Domain) (rp : Below_d M P L P r p) :
        ∃q,Below_d M P L P q r∧PrikryBitsDecided (M:=M) α P L b τ q Y := by
      obtain ⟨q,qd,qr⟩ := dense r ((pc r).mp rp.1) ((order r p).mp rp.2.2).2.2
      obtain ⟨qp,qdec⟩ := (dr q).mp qd
      exact ⟨q,⟨qp,fun eq=>KP.mem_irrefl_d K P (eq ▸ qp),(order q r).mpr ⟨qp,rp.1,qr⟩⟩,qdec⟩
    refine ⟨fun iy=>reg.2 p pp pn (fun r rp=>by
      obtain ⟨q,qr,qd⟩ := loc r rp
      exact ⟨q,qr,(qd.2 i ia a ck).1 iy⟩),?_⟩
    intro ni
    apply (prikry_negmem_iff Z).mpr
    exact (regular_neg_l O reg.1).2 p pp pn (fun r rp=>by
      obtain ⟨q,qr,qd⟩ := loc r rp
      exact ⟨q,qr,(prikry_negmem_iff Z).mp ((qd.2 i ia a ck).2 ni)⟩)

include Z in
theorem prikry_canonical_counted_vote {w F X U P L b τ t C α Y E : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (O : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (bp : M.mem b P) (nt : Name_d M P τ)
    (ef : M.IsSetFunctionFromTo J E w α) (eo : M.IsSetSurjectiveOnto J E w α)
    (vote : PrikryPureVoteSet Z w F X U P L b τ t C α Y) :
    ∃ D V p,(∀q,M.mem q D↔M.mem q P∧PrikryBitsDecided (M:=M) α P L b τ q Y)∧
      PrikryPureUnion Z w F X U C D t V∧MathiasTree Z w F X U t V∧M.MemberSubset V C∧
      KPair_d M p t V∧PrikryBitsDecided (M:=M) α P L b τ p Y := by
  obtain ⟨D,reg,dr⟩ := prikry_all_vote_regular Z O pc order (fun i iy=>((vote i).mp iy).1)
  obtain ⟨W,q,wt,wc,qw,dec⟩ := prikry_counted_vote_decides Z hw dc space ult cc O ct pc order bp nt ef eo vote
  have yes : PrikryPureAt Z w F X U C D t := ⟨q,(dr q).mpr ⟨(pc q).mpr ⟨t,W,qw,wt⟩,dec⟩,W,qw,wt,wc⟩
  obtain ⟨V,p,vr,vt,vc,pv,pd⟩ := prikry_pure_union Z ult reg yes
  exact ⟨D,V,p,dr,vr,vt,vc,pv,((dr p).mp pd).2⟩

#print axioms prikry_canonical_counted_vote
end UltimateL.RouteCol
