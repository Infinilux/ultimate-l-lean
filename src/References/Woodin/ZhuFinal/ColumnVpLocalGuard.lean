import ColumnVpTape
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate VpLocalGuard / vpLocalGuard_m (w C B L z E T tu td te tv tape) in M using Z,J :=
  ⟪(∀ i p,VpTapeH(tape,i,p) → p ∈ C ∧ p ≠ z) ∧
  (∀ i p j n m a,VpTapeH(tape,i,p) → kpair0_sat_l(a,j,n) → rd_entry0_sat_l(p,a,T) →
    VpTapeReal(tape,j,m) → m=n) ∧
  (∀ i ∈ w,∀ j ∈ w,∀ a k p q r,NatTriple(tu,i,j,a) → VpTapeSelect(tape,a,k) →
    VpTapeH(tape,i,p) → VpTapePlay(tape,j,q) → VpTapeH(tape,k,r) →
    q ∈ C → q ≠ z → rd_entry0_sat_l(p,q,L) → r=q) ∧
  (∀ i ∈ w,∀ j ∈ w,∀ a k p q r,NatTriple(td,i,j,a) → VpTapeSelect(tape,a,k) →
    VpTapeH(tape,i,p) → VpTapeH(tape,j,q) → VpTapeH(tape,k,r) →
    rd_entry0_sat_l(r,p,L) ∧ rd_entry0_sat_l(r,q,L)) ∧
  (∀ i ∈ w,∀ a k p r,NatTriple(te,i,i,a) → VpTapeSelect(tape,a,k) →
    VpTapePlay(tape,i,p) → VpTapeH(tape,k,r) → p ∈ B → rd_entry0_sat_l(p,r,E)) ∧
  (∀ i ∈ w,∀ a k n r,NatTriple(tv,i,i,a) → VpTapeSelect(tape,a,k) →
    VpTapeReal(tape,i,n) → VpTapeH(tape,k,r) → ∃ b,kpair0_sat_l(b,i,n) ∧ rd_entry0_sat_l(r,b,T))⟫

set_predicate VpStrategyGuard / vpStrategyGuard_m (w F σ tape) in M using J,Z.1 :=
  ⟪∀ n ∈ w,gm_turn_sat_l[true] (w,n) → ∀ s ∈ F,
    (∀ i p,rd_entry0_sat_l(i,p,s) → i ∈ n ∧ VpTapePlay(tape,i,p)) →
    (∀ i ∈ n,∃ p,rd_entry0_sat_l(i,p,s)) →
    ∀ a,VpTapePlay(tape,n,a) → rd_entry0_sat_l(s,a,σ)⟫

include Z in
theorem vp_local_guard_of_output {w Q C B L z E T tu td te tv tape y play h s H P : M.Domain}
    (yf : M.IsSetFunctionFromTo J y w w) (hf : M.IsSetFunctionFromTo J h w w)
    (_pf : M.IsSetFunctionFromTo J play w Q)
    (mat : VpTapeMatches (M:=M) tape y play h s)
    (enum : ∀ p,M.mem p H ↔ ∃ i,M.mem i w ∧ VpHEntry (M:=M) play h i p)
    (filt : VpInducedFilter (M:=M) C L z P H)
    (digit : ∀ a,M.mem a y ↔ ∃ p,M.mem p H ∧ Rd_entry_d p a T)
    (select : ∀ a k,Rd_entry_d a k s → VpSelectOK Z w C B L z E T y play h tu td te tv a k)
    (uw : M.mem tu w) (dw : M.mem td w) (ew : M.mem te w) (vw : M.mem tv w) :
    VpLocalGuard Z w C B L z E T tu td te tv tape := by
  have inH i p (ip : VpTapeH (M:=M) tape i p) : M.mem p H := by
    obtain ⟨j,ij,jp⟩ := (mat.filter i p).mp ip
    exact (enum p).mpr ⟨i,hf.input_mem_of_pairMember ij,j,ij,jp⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i p ip
    have h := filt.2.1 p (inH i p ip)
    exact ⟨h.1,h.2.2⟩
  · intro i p j n m a ip ajn pa jm
    have jn : Rd_entry_d j n y := ⟨a,ajn,(digit a).mpr ⟨p,inH i p ip,pa⟩⟩
    have eq := yf.1.2 j m n ((mat.real j m).mp jm) jn
    exact eq ▸ fun _=>Iff.rfl
  · intro i iw j jw a k p q r aid ak ip jq kr qc nz pq
    have need := select a k ((mat.select a k).mp ak) tu uw i iw j jw aid
    exact need.1 (fun _=>Iff.rfl) p q r ((mat.filter i p).mp ip)
      ((mat.playRead j q).mp jq) ((mat.filter k r).mp kr) qc nz pq
  · intro i iw j jw a k p q r aid ak ip jq kr
    have need := select a k ((mat.select a k).mp ak) td dw i iw j jw aid
    exact need.2.1 (fun _=>Iff.rfl) p q r ((mat.filter i p).mp ip)
      ((mat.filter j q).mp jq) ((mat.filter k r).mp kr)
  · intro i iw a k p r aid ak ip kr pb
    have need := select a k ((mat.select a k).mp ak) te ew i iw i iw aid
    exact need.2.2.1 (fun _=>Iff.rfl) p r ((mat.playRead i p).mp ip)
      ((mat.filter k r).mp kr) pb
  · intro i iw a k n r aid ak in' kr
    have need := select a k ((mat.select a k).mp ak) tv vw i iw i iw aid
    exact need.2.2.2 (fun _=>Iff.rfl) n r ((mat.real i n).mp in') ((mat.filter k r).mp kr)

include Z in
theorem vp_strategy_guard_of_follows {w Q F σ tape y play h s : M.Domain}
    (fs : Fseq_space_d J w Q F) (pf : M.IsSetFunctionFromTo J play w Q)
    (mat : VpTapeMatches (M:=M) tape y play h s) (follow : Gm_follows_d J true w σ play) :
    VpStrategyGuard Z w F σ tape := by
  intro n nw turn t tf read total a na
  obtain ⟨m,mw,tm⟩ := (fs t).mp tf
  have eq : m=n := Z.1.eq_of_same_members m n fun i=>⟨fun im=>by
    obtain ⟨p,_,ip⟩ := tm.2.2 i im
    exact (read i p ip).1,fun in'=>by
    obtain ⟨p,ip⟩ := total i in'
    exact tm.input_mem_of_pairMember ip⟩
  subst m
  have cut : M.IsRestrictionOf J t play n := ⟨tm.1.1,fun i p=>⟨fun ip=>⟨(read i p ip).1,(mat.playRead i p).mp (read i p ip).2⟩,
    fun ⟨in',ip⟩=>by
      obtain ⟨q,_,iq⟩ := tm.2.2 i in'
      have r := pf.1.2 _ _ _ ((mat.playRead i q).mp (read i q iq).2) ip
      exact r ▸ iq⟩⟩
  exact follow n nw turn t cut a ((mat.playRead n a).mp na)

#print axioms vp_local_guard_of_output
#print axioms vp_strategy_guard_of_follows
end UltimateL.RouteCol
