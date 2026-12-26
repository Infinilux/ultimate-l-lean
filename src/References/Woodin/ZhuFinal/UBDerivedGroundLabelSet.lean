import UBDerivedBranchLabelForcing
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

noncomputable def vpGroundLabelBody (φ:Formula 1 7) : Formula 1 10 :=
  .conj (kpair0_m (.bound 2) (.bound 1) .newest)
    (.conj (rd_entry0_m (.bound 1) (.bound 5) (.bound 6))
      (φ.rename (fun i=>([7,6,0,3,5,4,1]:List (Fin 10)).get i)))
theorem vpGroundLabelBody_closed {φ:Formula 1 7} (cl:φ.FreeClosed):(vpGroundLabelBody φ).FreeClosed:=by
  exact ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,(Definitional.Formula.freeClosed_rename ..).mpr cl⟩
noncomputable def vpGroundLabelSchemaOf (φ:Formula 1 7) (cl:φ.FreeClosed) : BinarySchema 6:=
  ⟨Definitional.ClosedFormula.of_open (.conj (.conj (.mem (.bound 1) (.bound 7)) (.mem .newest (.bound 6)))
      (.existsE (.existsE (vpGroundLabelBody φ)))) ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,vpGroundLabelBody_closed cl⟩⟩
noncomputable def vpGroundLabelSchema : BinarySchema 6:=vpGroundLabelSchemaOf vp_force_deck_digit_m vp_force_deck_digit_closed

include Z in
theorem vp_ground_label_read_of (φ:Formula 1 7) (cl:φ.FreeClosed) (Q L b τ Ω C a v:M.Domain):
    (vpGroundLabelSchemaOf φ cl).denote ⟨fun i=>[τ,b,L,Q,C,Ω].get i,fun _=>b⟩ a v↔
      M.mem a Ω∧M.mem v C∧∃ p i,KPair_d M v p i∧Rd_entry_d p b L∧
        Formula.satisfies (⟨fun j=>[Q,L,i,a,b,τ,p].get j,fun _=>b⟩:Env M 7) φ := by
  simp only [vpGroundLabelSchemaOf,schema_eval,Definitional.ClosedFormula.erase_of_open,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_exists_iff,vpGroundLabelBody,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,Formula.satisfies_rename]
  change (M.mem a Ω ∧ M.mem v C) ∧ (∃ p i,KPair_d M v p i ∧ Rd_entry_d p b L ∧ _) ↔ _
  refine Iff.trans (and_congr_right fun _=>?_) and_assoc
  apply exists_congr;intro p;apply exists_congr;intro i
  apply and_congr_right;intro _;apply and_congr_right;intro _
  exact Formula.closed_env_l _ cl (funext (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i)))))))))

include Z in
theorem vp_ground_label_read (Q L b τ Ω C a v:M.Domain):
    vpGroundLabelSchema.denote ⟨fun i=>[τ,b,L,Q,C,Ω].get i,fun _=>b⟩ a v↔
      M.mem a Ω∧M.mem v C∧ ∃ p i,KPair_d M v p i∧Rd_entry_d p b L∧VpForcedDeckDigit Q L i a b τ p := by
  refine (vp_ground_label_read_of Z vp_force_deck_digit_m vp_force_deck_digit_closed Q L b τ Ω C a v).trans ?_
  apply and_congr_right;intro _;apply and_congr_right;intro _
  apply exists_congr;intro p;apply exists_congr;intro i
  apply and_congr_right;intro _;apply and_congr_right;intro _
  exact vp_force_deck_digit_read Z ⟨fun j=>[Q,L,i,a,b,τ,p].get j,fun _=>b⟩

include Z in
theorem vp_ground_label_relation (Q L b τ Ω C:M.Domain):
    ∃ H,∀ a v,Rd_entry_d a v H↔M.mem a Ω∧M.mem v C∧
      ∃ p i,KPair_d M v p i∧Rd_entry_d p b L∧VpForcedDeckDigit Q L i a b τ p := by
  obtain ⟨V,vu⟩:=KP.exists_unionOfTwo K Ω C
  obtain ⟨H,_,hr⟩:=ZF.exists_setRelationOn_of_denote Z J vpGroundLabelSchema
    ⟨fun i=>[τ,b,L,Q,C,Ω].get i,fun _=>b⟩ V
  refine ⟨H,fun a v=>(hr a v).trans ?_⟩
  exact ⟨fun h=>(vp_ground_label_read Z Q L b τ Ω C a v).mp h.2.2,
    fun h=>⟨(vu a).mpr (.inl h.1),(vu v).mpr (.inr h.2.1),(vp_ground_label_read Z Q L b τ Ω C a v).mpr h⟩⟩

include Z in
theorem vp_ground_possible_labels (CZ:M.Models ZFC) (count:∃ d:Nat→M.Domain,Function.Surjective d)
    {w Ω Y F T S μ Q L b τ : M.Domain} (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal J w μ)
    (qsz:M.CardinalLessOrEqual J Q μ) (O:Cond_order_d M Q L Q) (bp:M.mem b Q)
    (deck:∀ G (gen:Generic_d M Q L Q G),G b→
      let E:=extension_l M Z Q L Q G
      let ZE:=preserves_zf_l O Z gen
      ∃ e:FullMap M E, (∀ a,Gval_d M Q L Q G a (e.map a))∧
      ∃ h,Qval_d M Q L Q G τ h∧VpBranchDeck ZE (e.map w) (e.map Ω) (e.map Y) (e.map F) (e.map T) (e.map S) (e.map μ) h) :
    ∃ A,M.MemberSubset A Ω∧M.CardinalLessOrEqual J A μ∧
      ∀ G (gen:Generic_d M Q L Q G),G b→
        let E:=extension_l M Z Q L Q G
        let ZE:=preserves_zf_l O Z gen
        ∃ e:FullMap M E, (∀ a,Gval_d M Q L Q G a (e.map a))∧
        ∃ h,Qval_d M Q L Q G τ h∧VpBranchDeck ZE (e.map w) (e.map Ω) (e.map Y) (e.map F) (e.map T) (e.map S) (e.map μ) h∧
        ∀ i a,Rd_entry_d i a h→E.mem a (e.map A) := by
  obtain ⟨C,prod⟩:=ZF.exists_cartesianProduct Z J Q μ
  obtain ⟨H,hr⟩:=vp_ground_label_relation Z Q L b τ Ω C
  obtainₛ A,ar:=⟪a ∈ Ω | ∃ v∈C,rd_entry0_sat_l(a,v,H)⟫
  obtain ⟨f,ff,fr⟩:=ZFC.uniformize_l J CZ (X:=A) (Y:=C) (R:=H) (fun a aa=>((ar a).mp aa).2)
  have uniq a a' v (av:Rd_entry_d a v H) (a'v:Rd_entry_d a' v H):a=a' := by
    obtain ⟨aΩ,vC,p,i,vp,pb,fa⟩:=(hr a v).mp av
    obtain ⟨a'Ω,_,p',i',vp',p'b,fa'⟩:=(hr a' v).mp a'v
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vp vp'
    obtain ⟨p0,pp,i0,ii,cp⟩:=(prod v).mp vC
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M vp cp
    obtain ⟨d,onto⟩:=count
    obtain ⟨G,gen,pg⟩:=internal_generic_l O d onto pp (fun eq=>KP.mem_irrefl_d K Q (eq ▸ pp))
    have bg:=gen.upward p b pg bp pb
    obtain ⟨e,ground,h,hv,hd⟩:=deck G gen bg
    have va:=vp_deck_digit_accepted Z O gen bg pg e ground hv fa
    have va':=vp_deck_digit_accepted Z O gen bg pg e ground hv fa'
    exact e.inj ((fn0_function_l (ZF.modelsKP (preserves_zf_l O Z gen)) hd.1).1.2 _ _ _ va va')
  have fi:M.IsSetInjectionFromTo J f A C:=⟨ff,fun a a' v av a'v=>uniq a a' v (fr a v av) (fr a' v a'v)⟩
  obtain ⟨id,idI⟩:=ZF.exists_inclusionInjection Z J (fun _ (h:M.mem _ μ)=>h)
  obtain ⟨j,ji⟩:=ZF.infinite_product_l J Z hw inf qsz ⟨id,idI⟩ prod
  refine ⟨A,fun a aa=>((ar a).mp aa).1,ZF.exists_compositionInjection Z J fi ji,?_⟩
  intro G gen bg E ZE
  obtain ⟨e,ground,h,hv,hd⟩:=deck G gen bg
  refine ⟨e,ground,h,hv,hd,?_⟩
  intro i a ia
  have hf:=fn0_function_l (ZF.modelsKP ZE) hd.1
  obtain ⟨i',im,rfl⟩:=(e.full μ i).mp (hf.input_mem_of_pairMember ia)
  obtain ⟨a',aΩ,rfl⟩:=(e.full Ω a).mp (hf.output_mem_of_pairMember ia)
  obtain ⟨p,pg,pb,force⟩:=vp_deck_digit_condition Z O gen bg e ground hv ia
  obtain ⟨v,vp⟩:=J.total p i'
  have vc:=(prod v).mpr ⟨p,pb.1,i',im,vp⟩
  exact e.mem.mpr ((ar a').mpr ⟨aΩ,v,vc,(hr a' v).mpr ⟨aΩ,vc,p,i',vp,pb.2.2,force⟩⟩)

#print axioms vp_ground_label_read
#print axioms vp_ground_possible_labels
end UltimateL.HODSeat.RelativeDegree.Vopenka
