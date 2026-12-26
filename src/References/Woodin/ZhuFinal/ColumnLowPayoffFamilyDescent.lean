import ColumnLowCodeFamilyDescent
import ColumnDirectBinaryTable

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 5000000

noncomputable def lowFamilyPayoff (φ:Formula 1 2):Formula 1 4:=
  .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
    ((vpPay_m φ).bind (fun i=>Fin.cases .newest (fun _=>.bound 1) i)))

theorem lowFamilyPayoff_closed (φ:Formula 1 2) (cl:φ.FreeClosed):
    (lowFamilyPayoff φ).FreeClosed:=by
  exact ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i=>Fin.cases rfl (fun _=>rfl) i) _).mpr (vpPay_closed φ cl)⟩

noncomputable def lowFamilyPayoffQuery (φ:Formula 1 2) (cl:φ.FreeClosed):BinarySchema 2:=
  ⟨closedₛ[lowFamilyPayoff_closed φ cl] lowFamilyPayoff φ⟩

theorem low_family_payoff_query_read {L:Structure.{0}} (ZL:L.Models ZF)
    (φ:Formula 1 2) (cl:φ.FreeClosed) (F p i x:L.Domain):
    (lowFamilyPayoffQuery φ cl).denote (⟨fun j=>[p,F].get j,fun _=>p⟩:Env L 2) i x↔
      ∃S,Rd_entry_d i S F∧Formula.satisfies (⟨fun j=>[S,x].get j,fun _=>S⟩:Env L 2) (vpPay_m φ):=by
  rw [BinarySchema.denote_iff]
  simp only [lowFamilyPayoffQuery,Definitional.ClosedFormula.erase_of_open,lowFamilyPayoff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZL.1,Formula.satisfies_bind]
  apply exists_congr
  intro S
  apply and_congr Iff.rfl
  apply Formula.closed_env_l _ (vpPay_closed φ cl)
  exact funext (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0)))

/-- Given the literal old code family, construct an actual old real-set
family from a single finite L(S,x) reader. No external choice of the
real sections enters this theorem. -/
theorem low_payoff_family {L:Structure.{0}} (ZL:L.Models ZF)
    {R δ F P:L.Domain} (ff:L.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZL)) F δ P)
    (φ:Formula 1 2) (cl:φ.FreeClosed):
    ∃ G Q,L.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZL)) G δ Q∧
      ∀i S A,Rd_entry_d i S F→Rd_entry_d i A G→
        ∀x,L.mem x A↔L.mem x R∧Formula.satisfies
          (⟨fun j=>[S,x].get j,fun _=>S⟩:Env L 2) (vpPay_m φ):=by
  let KL:=ZF.modelsKP ZL
  let JL:=kp_pair_l KL
  let ρ:Env L 2:=⟨fun j=>[R,F].get j,fun _=>R⟩
  obtain ⟨A,ar⟩:=vp_direct_binary_table ZL (lowFamilyPayoffQuery φ cl) ρ δ R
  obtainₛ Pow,pw:=⟪𝒫(R)⟫
  obtainₛ (point) G,gf,gr:=⟪i∈δ ↦ B∈Pow | ∀x,x∈B↔x∈R∧rd_entry0_sat_l(i,x,A)⟫ using JL
  case value =>
    intro i ii
    obtainₛ B,br:=⟪x∈R | rd_entry0_sat_l(i,x,A)⟫
    exact ⟨B,(pw B).mpr (fun x xb=>((br x).mp xb).1),br,
      fun C cr=>ZL.1.eq_of_same_members _ _ fun x=>(br x).trans (cr x).symm⟩
  refine ⟨G,Pow,gf,?_⟩
  intro i S B is ib x
  refine (((gr i B).mp ib).2 x).trans ⟨?_,?_⟩
  · rintro ⟨xr,ix⟩
    obtain ⟨_,_,hit⟩:=(ar i x).mp ix
    obtain ⟨T,it,rt⟩:=(low_family_payoff_query_read ZL φ cl F R i x).mp hit
    exact ⟨xr,(ff.1.2 _ _ _ it is) ▸ rt⟩
  · rintro ⟨xr,hit⟩
    exact ⟨xr,(ar i x).mpr ⟨ff.input_mem_of_pairMember is,xr,(low_family_payoff_query_read ZL φ cl F R i x).mpr ⟨S,is,hit⟩⟩⟩

/-- Exact matching of the whole old code family and whole payoff family
in a same-real all-ordinal full map. This is stronger than pointwise
membership of each individual section in the lower model. -/
theorem low_payoff_family_down (e:FullMap N M)
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {R δ F P:N.Domain} {H Q:M.Domain}
    (ff:N.IsSetFunctionFromTo I F δ P) (hf:M.IsSetFunctionFromTo J H (e.map δ) Q)
    (φ:Formula 1 2) (cl:φ.FreeClosed)
    (law:∀i S A,Rd_entry_d i S (e.map F)→Rd_entry_d i A H→
      ∀x,M.mem x A↔M.mem x (e.map R)∧Formula.satisfies
        (⟨fun j=>[S,x].get j,fun _=>S⟩:Env M 2) (vpPay_m φ)):
    ∃G P',N.IsSetFunctionFromTo I G δ P'∧e.map G=H∧
      ∀i S A,Rd_entry_d i S F→Rd_entry_d i A G→
        ∀x,N.mem x A↔N.mem x R∧Formula.satisfies
          (⟨fun j=>[S,x].get j,fun _=>S⟩:Env N 2) (vpPay_m φ):=by
  obtain ⟨G,P',gf,read⟩:=low_payoff_family W ff φ cl
  let entry:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have imagePay S x:Formula.satisfies (⟨fun j=>[S,x].get j,fun _=>S⟩:Env N 2) (vpPay_m φ)↔
      Formula.satisfies (⟨fun j=>[e.map S,e.map x].get j,fun _=>e.map S⟩:Env M 2) (vpPay_m φ):=
    (vpPay_image Z W e allOrd φ cl _).trans (Formula.closed_env_l _ (vpPay_closed φ cl)
      (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0)))))
  have rowEq i A B (ia:Rd_entry_d i A G) (ib:Rd_entry_d (e.map i) B H):e.map A=B:=by
    obtain ⟨S,_,is⟩:=ff.2.2 i (gf.input_mem_of_pairMember ia)
    have qr:=law _ _ _ ((entry i S F).mp is) ib
    refine Z.1.eq_of_same_members _ _ fun x=>⟨?_,?_⟩
    · intro xa
      obtain ⟨u,ua,rfl⟩:=(e.full A x).mp xa
      obtain ⟨ur,up⟩:=(read i S A is ia u).mp ua
      exact (qr _).mpr ⟨e.mem.mpr ur,(imagePay S u).mp up⟩
    · intro xb
      obtain ⟨xr,xp⟩:=(qr x).mp xb
      obtain ⟨u,ur,rfl⟩:=(e.full R x).mp xr
      exact e.mem.mpr ((read i S A is ia u).mpr ⟨ur,(imagePay S u).mpr xp⟩)
  refine ⟨G,P',gf,?_,read⟩
  have gi:=KP.kp_function_from_to_image_l k K e.map e.inj e.full gf
  apply gi.1.1.eq_of_pairMember_iff Z.1 hf.1.1
  intro i A
  constructor
  · intro ia
    obtain ⟨i',A',ia',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ia
    obtain ⟨B,_,ib⟩:=hf.2.2 (e.map i') (e.mem.mpr (gf.input_mem_of_pairMember ia'))
    exact (rowEq i' A' B ia' ib).symm ▸ ib
  · intro ia
    obtain ⟨i',ii,rfl⟩:=(e.full δ i).mp (hf.input_mem_of_pairMember ia)
    obtain ⟨A',_,ia'⟩:=gf.2.2 i' ii
    exact (rowEq i' A' A ia' ia) ▸ ((entry i' A' G).mp ia')

#print axioms low_payoff_family
#print axioms low_payoff_family_down
end UltimateL.RouteCol
