import UBOrdinalPacketDecode
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

def LocalRootRead {C x S : N.Domain} (seed : Seed (M:=N) C x S) : Prop :=
  PackedRootRead (la_model_zf_l S W seed.transitive)
    (⟨C,seed.contains_left W⟩ : (relativeModel W S).Domain) ⟨x,seed.contains_right W⟩
def LocalRankRead {C x S : N.Domain} (seed : Seed (M:=N) C x S) : Prop :=
  PackedRankRead (la_model_zf_l S W seed.transitive)
    (⟨C,seed.contains_left W⟩ : (relativeModel W S).Domain) ⟨x,seed.contains_right W⟩

def compose_full {L : Structure.{0}} (e : FullMap N M) (j : FullMap L N) : FullMap L M where
  map x := e.map (j.map x)
  inj _ _ eq := j.inj (e.inj eq)
  full a y := by
    constructor
    · intro h
      obtain ⟨z,za,rfl⟩ := (e.full _ _).mp h
      obtain ⟨x,xa,rfl⟩ := (j.full _ _).mp za
      exact ⟨x,xa,rfl⟩
    · rintro ⟨x,xa,rfl⟩
      exact e.mem.mpr (j.mem.mpr xa)

include W in
theorem packed_root_read_exact {C x : N.Domain}
    {w μ A E N₀ L p ce cl pr H n : N.Domain}
    (packet : RootPacket W w μ A E N₀ L p ce cl pr H n C) :
    PackedRootRead W C x ↔ RootRead W A E N₀ L p x := by
  constructor
  · rintro ⟨w',μ',A',E',N',L',p',ce',cl',pr',H',n',pk,read⟩
    obtain ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩ := root_packet_unique W packet pk
    exact read
  · intro read
    exact ⟨w,μ,A,E,N₀,L,p,ce,cl,pr,H,n,packet,read⟩

include W in
theorem packed_rank_read_exact {C x : N.Domain}
    {w μ A E N₀ L h δ z O ce cl ch zs co H n : N.Domain}
    (packet : RankPacket W w μ A E N₀ L h δ z O ce cl ch zs co H n C) :
    PackedRankRead W C x ↔ RankPayoffRead W w A E N₀ L h δ z O x := by
  constructor
  · rintro ⟨w',μ',A',E',N',L',h',δ',z',O',ce',cl',ch',zs',co',H',n',pk,read⟩
    obtain ⟨rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := rank_packet_unique W packet pk
    exact read
  · intro read
    exact ⟨w,μ,A,E,N₀,L,h,δ,z,O,ce,cl,ch,zs,co,H,n,packet,read⟩

include Z W in
/-- Full local infinity-Borel conclusion given the existing local Wadge
prewellorder bound and power-set coding. The two alternative fixed
first-order readers need only the one code and the individual real.
The smaller L(code,x) may omit almost all reals. -/
theorem local_infinity_borel_of_compressed (e : FullMap N M) (inner : Im_d e.map)
    {w R B μ Q : N.Domain} (hw : N.IsOmega w) (real : Baire_d J w R)
    (upper : Baire_d I (e.map w) (e.map R))
    (oμ : N.IsOrdinal μ) (wμ : N.MemberSubset w μ)
    (words : Fseq_space_d J w w Q)
    (powers : ∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C)
    (comp :
      (∃ A E C D q, SmallDiagram (e.map μ) (e.map Q) A E C D ∧ M.mem q A ∧
        ∀ x, M.mem x (e.map R) → ∀ V, Bsem_d I A E C D x V → (M.mem q V ↔ M.mem x (e.map B))) ∨
      (∃ A E C D h δ z g P, SmallDiagram (e.map μ) (e.map Q) A E C D ∧
        M.IsOrdinal δ ∧ M.MemberSubset δ (e.map μ) ∧ M.mem z δ ∧ M.IsSetFunctionFromTo I h δ A ∧
        M.IsSetFunctionFromTo I g (e.map R) δ ∧ M.IsSetSurjectiveOnto I g (e.map R) δ ∧
        (∀ x i, Rd_entry_d x i g ↔ M.mem x (e.map R) ∧ SmallRank Z A E C D h δ z x i) ∧
        GhPackedOrdinalRank Z (e.map w) (e.map R) g P ∧ Reduces (M:=M) (e.map w) (e.map R) (e.map B) P)) :
    ∃ τ S, N.IsOrdinal τ ∧ N.MemberSubset S τ ∧
      ((∀ x, N.mem x R → ∀ U (seed : Seed (M:=N) S x U), (N.mem x B ↔ LocalRootRead W seed)) ∨
       (∀ x, N.mem x R → ∀ U (seed : Seed (M:=N) S x U), (N.mem x B ↔ LocalRankRead W seed))) := by
  have eQ := image_fseq_l W Z e.map e.inj e.full hw upper.1 words
  have pairTy {A E C D : M.Domain} (diag : SmallDiagram (e.map μ) (e.map Q) A E C D) : PairTyped (e.map μ) E := by
    intro p pe
    obtain ⟨u,v,ua,va,uv⟩ := diag.edges p pe
    exact ⟨u,diag.small u ua,v,diag.small v va,uv⟩
  have labelTy {A E C D : M.Domain} (diag : SmallDiagram (e.map μ) (e.map Q) A E C D) : LabelTyped (e.map w) (e.map μ) D := by
    intro p pd
    obtain ⟨u,t,ua,tq,ut⟩ := diag.labels p pd
    obtain ⟨n,nw,tf⟩ := (eQ t).mp tq
    exact ⟨u,diag.small u ua,t,ut,n,nw,fn0_of_function_l K tf⟩
  rcases comp with ⟨A,E,C,D,q,diag,qa,read⟩|⟨A,E,C,D,h,δ,z,g,P,diag,oδ,δμ,zδ,hi,gf,onto,rg,pack,F,map,red⟩
  · obtain ⟨a,e',c,d,ea,ee,ec,ed,wf⟩ := small_diagram_fields_down Z W e hw oμ wμ words powers diag
    obtain ⟨r,ra,er⟩ := (e.full a q).mp (ea.symm ▸ qa)
    have aμ : N.MemberSubset a μ := (image_subset_iff_l e.map e.inj e.full).mp (ea.symm ▸ diag.small)
    have cμ : N.MemberSubset c μ := (image_subset_iff_l e.map e.inj e.full).mp
      (ec.symm ▸ (show M.MemberSubset C (e.map μ) from fun t tc=>diag.small t (diag.neg t tc)))
    have et := pair_typed_down Z W e (ee.symm ▸ pairTy diag)
    have lt := label_typed_down Z W e hw (ed.symm ▸ labelTy diag)
    obtain ⟨S,H,n,bnd,ce,cl,pr,sord,on,ob,bd,seq,packet⟩ :=
      root_packet_exists W hw oμ aμ cμ et lt (oμ.mem (aμ r ra))
    obtainₛ V,vr := ⟪{S}⟫
    obtain ⟨τ,oτ,sub⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l W) V
    refine ⟨τ,S,oτ,fun y ys=>sub S ((vr S).mpr rfl) y ys (sord y ys),.inl ?_⟩
    intro x xr U seed
    let L₀ := relativeModel W U
    let W₀ := la_model_zf_l U W seed.transitive
    let jinner := la_inner_l W seed.transitive
    let j : FullMap L₀ N := ⟨Subtype.val,jinner.inj,jinner.full⟩
    let S₀ : L₀.Domain := ⟨S,seed.contains_left W⟩
    let x₀ : L₀.Domain := ⟨x,seed.contains_right W⟩
    obtain ⟨w₀,μ₀,a₀,e₀,c₀,d₀,p₀,ce₀,cl₀,pr₀,H₀,n₀,pk,ew,eμ,ea₀,ee₀,ec₀,ed₀,ep₀⟩ :=
      root_packet_decode W W₀ j jinner (S₀:=S₀) on ob bd seq packet
    have wf₀ : Wf_rel_d (j.map a₀) (j.map e₀) := ea₀.symm ▸ ee₀.symm ▸ wf
    have readN : RootRead W a e' c d r x ↔ N.mem x B := by
      obtain ⟨T,st,unique⟩ := bsem_exists_unique_l J W wf c d x
      have truth := read (e.map x) (e.mem.mpr xr) (e.map T)
        (ea ▸ ee ▸ ec ▸ ed ▸ bool_sem_image Z W e st)
      have iffT : N.mem r T ↔ N.mem x B := e.mem.symm.trans ((er ▸ truth).trans e.mem)
      exact ⟨fun ⟨V,sv,rv⟩=>iffT.mp ((unique V sv) ▸ rv),fun xb=>⟨T,st,iffT.mpr xb⟩⟩
    have rootEq := root_read_any_inner W W₀ j (x:=x₀) (p:=p₀) (C:=c₀) (D:=d₀) wf₀
    rw [ea₀,ee₀,ec₀,ed₀,ep₀] at rootEq
    exact (readN.symm.trans rootEq.symm).trans ((packed_root_read_exact W₀ (x:=x₀) pk).symm)
  · obtain ⟨a,e',c,d,h₀,δ₀,z₀,O,ea,ee,ec,ed,eh,eδ,ez,wf,oty,resp⟩ :=
      rank_fields_down Z W e inner (B:=e.map B) (P:=P) (g:=g) hw upper oμ wμ words powers diag oδ δμ zδ hi map
    have aμ : N.MemberSubset a μ := (image_subset_iff_l e.map e.inj e.full).mp (ea.symm ▸ diag.small)
    have cμ : N.MemberSubset c μ := (image_subset_iff_l e.map e.inj e.full).mp
      (ec.symm ▸ (show M.MemberSubset C (e.map μ) from fun t tc=>diag.small t (diag.neg t tc)))
    have et := pair_typed_down Z W e (ee.symm ▸ pairTy diag)
    have lt := label_typed_down Z W e hw (ed.symm ▸ labelTy diag)
    have ht : PairTyped μ h₀ := by
      apply pair_typed_down Z W e
      rw [eh]
      intro p ph
      obtain ⟨i,t,it⟩ := hi.1.1 p ph
      exact ⟨i,δμ i (hi.input_mem_of_pairMember ⟨p,it,ph⟩),t,diag.small t (hi.output_mem_of_pairMember ⟨p,it,ph⟩),it⟩
    -- Use the same literal response code fields; its type bound is
    -- extracted from the actual continuous-map construction.
    have ot : ResponseTyped w O := by
      intro p po
      obtain ⟨s,j,sj,sf,i,a,iw,aw,ia⟩ := oty p po
      exact ⟨s,j,sj,sf,i,iw,a,aw,ia⟩
    have oδ₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (eδ.symm ▸ oδ)
    have oz₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (ez.symm ▸ oδ.mem zδ)
    obtain ⟨S,H,n,bnd,ce,cl,ch,zs,co,sord,on,ob,bd,seq,packet⟩ :=
      rank_packet_exists W hw oμ aμ cμ et lt ht ot oδ₀ oz₀
    obtainₛ V,vr := ⟪{S}⟫
    obtain ⟨τ,oτ,sub⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l W) V
    refine ⟨τ,S,oτ,fun y ys=>sub S ((vr S).mpr rfl) y ys (sord y ys),.inr ?_⟩
    intro x xr U seed
    let L₀ := relativeModel W U
    let W₀ := la_model_zf_l U W seed.transitive
    let jinner := la_inner_l W seed.transitive
    let j : FullMap L₀ N := ⟨Subtype.val,jinner.inj,jinner.full⟩
    let S₀ : L₀.Domain := ⟨S,seed.contains_left W⟩
    let x₀ : L₀.Domain := ⟨x,seed.contains_right W⟩
    obtain ⟨w₂,μ₂,a₂,e₂,c₂,d₂,h₂,δ₂,z₂,O₂,ce₂,cl₂,ch₂,zs₂,co₂,H₂,n₂,pk,ew,eμ,ea₂,ee₂,ec₂,ed₂,eh₂,eδ₂,ez₂,eO₂⟩ :=
      rank_packet_decode W W₀ j jinner (S₀:=S₀) on ob bd seq packet
    let φ := compose_full e j
    have ew' : φ.map w₂=e.map w := congrArg e.map ew
    have ea' : φ.map a₂=A := (congrArg e.map ea₂).trans ea
    have ee' : φ.map e₂=E := (congrArg e.map ee₂).trans ee
    have ec' : φ.map c₂=C := (congrArg e.map ec₂).trans ec
    have ed' : φ.map d₂=D := (congrArg e.map ed₂).trans ed
    have eh' : φ.map h₂=h := (congrArg e.map eh₂).trans eh
    have eδ' : φ.map δ₂=δ := (congrArg e.map eδ₂).trans eδ
    have ez' : φ.map z₂=z := (congrArg e.map ez₂).trans ez
    have eO' : φ.map O₂=e.map O := congrArg e.map eO₂
    have hw₂ := pk.1
    have fx : Fn0_d w₂ w₂ x₀ := by
      let ρ : Env L₀ 2 := ⟨fun j=>[w₂,x₀].get j,fun _=>x₀⟩
      apply (fn0_sat_l W₀.1 ρ (.bound 0) (.bound 0) (.bound 1)).mp
      apply (delta0_image_l j.map j.inj j.full (fn0_delta_l (.bound (0:Fin 2)) (.bound 0) (.bound 1)) ρ).mpr
      apply (fn0_sat_l W.1 (image_env_l j.map ρ) (.bound 0) (.bound 0) (.bound 1)).mpr
      change Fn0_d (j.map w₂) (j.map w₂) x
      exact ew.symm ▸ fn0_of_function_l (ZF.modelsKP W) ((real.2 x).mp xr)
    have wf' : Wf_rel_d (φ.map a₂) (φ.map e₂) := by rw [ea',ee']; exact diag.wf
    have rank' : M.IsSetFunctionFromTo I g (e.map R) (φ.map δ₂) := eδ'.symm ▸ gf
    have rg' : ∀ y i, Rd_entry_d y i g ↔ M.mem y (e.map R) ∧
      SmallRank Z (φ.map a₂) (φ.map e₂) (φ.map c₂) (φ.map d₂) (φ.map h₂) (φ.map δ₂) (φ.map z₂) y i := by
      rw [ea',ee',ec',ed',eh',eδ',ez']; exact rg
    have r := rank_payoff_any_inner Z W₀ φ (x:=x₀) (w:=w₂) (O:=O₂) hw₂ (ew'.symm ▸ upper)
      fx wf' rank' rg' (ew'.symm ▸ pack) (ew'.symm ▸ map) red (eO'.symm ▸ resp)
    exact e.mem.symm.trans (r.symm.trans ((packed_rank_read_exact W₀ (x:=x₀) pk).symm))

#print axioms local_infinity_borel_of_compressed
end UltimateL.HODSeat.UBScaleSource
