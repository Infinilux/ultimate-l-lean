import UltimateL_Intro_ClosedTriples
import YesMetaZFC.SetTheory.Descriptive.Topology.Continuous
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! Exact single-real codes for ordinary continuous self-maps of the
internal Baire space, using the existing closed-triple decoder. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro.Wadge
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- The standard cylinder formulation of continuity gives a real code
for the actual function graph, with the third coordinate ignored. -/
theorem continuous_baire_graph_real_code {R f : M.Domain} {b : Basis M}
    (basis : b.Valid Z R) (cont : Cont_d I b.T R f) :
    ∃ c, M.mem c R ∧ ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
      (Read b c x y z ↔ M.PairMember I x y f) := by
  let k := ZF.modelsKP Z
  obtainₛ P,hP := ⟪R × R⟫ using I
  obtainₛ Q,hQ := ⟪R × P⟫ using I
  obtainₛ H,hH := ⟪r ∈ Q | ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, ∃ p ∈ P,
    kpair0_sat_l(p,y,z) ∧ kpair0_sat_l(r,x,p) ∧ rd_entry0_sat_l(x,y,f)⟫ using I
  have tri {x y z : M.Domain} (xr : M.mem x R) (yr : M.mem y R) (zr : M.mem z R) :
      Triple (M := M) H x y z ↔ M.PairMember I x y f := by
    constructor
    · rintro ⟨p,hp,r,hr,h⟩
      obtain ⟨_,x',_,y',_,z',_,p',_,p'y,rp',xy⟩ := (hH r).mp h
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hr rp'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp p'y
      exact xy
    · intro xy
      obtain ⟨p,hp⟩ := I.total y z
      have pP := (hP p).mpr ⟨y,yr,z,zr,hp⟩
      obtain ⟨r,hr⟩ := I.total x p
      exact ⟨p,hp,r,hr,(hH r).mpr ⟨(hQ r).mpr ⟨x,xr,p,pP,hr⟩,x,xr,y,yr,z,zr,p,pP,hp,hr,xy⟩⟩
  have closed : Closed (M := M) R b.T H := by
    intro x xr y yr z zr no
    obtain ⟨y₀,y₀R,xy₀⟩ := cont.1.2.2 x xr
    have ny : y₀ ≠ y := fun eq => no ((tri xr yr zr).mpr (eq ▸ xy₀))
    have yf := (basis.reals.2 y).mp yr
    have y₀f := (basis.reals.2 y₀).mp y₀R
    have mismatch : ∃ i a₀ a, M.mem i b.w ∧ M.PairMember I i a₀ y₀ ∧ M.PairMember I i a y ∧ a₀ ≠ a := by
      apply Classical.byContradiction
      intro no
      apply ny
      apply y₀f.1.1.eq_of_pairMember_iff Z.1 yf.1.1
      intro i a
      constructor
      · intro ia
        have iw := y₀f.input_mem_of_pairMember ia
        obtain ⟨v,_,iv⟩ := yf.2.2 i iw
        have eq : a = v := Classical.byContradiction (fun h => no ⟨i,a,v,iw,ia,iv,h⟩)
        exact eq.symm ▸ iv
      · intro ia
        have iw := yf.input_mem_of_pairMember ia
        obtain ⟨v,_,iv⟩ := y₀f.2.2 i iw
        have eq : v = a := Classical.byContradiction (fun h => no ⟨i,v,a,iw,iv,ia,h⟩)
        exact eq ▸ iv
    obtain ⟨i,a₀,a,iw,ia₀,ia,ne⟩ := mismatch
    obtain ⟨n,ni,nw⟩ := basis.reals.1.1.2 i iw
    obtain ⟨t₀,ft₀,cut₀,_⟩ := ds_prefix_l I Z basis.reals.1 y₀f nw
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z basis.reals.1 yf nw
    have t₀T := (basis.finite t₀).mpr ⟨n,nw,ft₀⟩
    have tT := (basis.finite t).mpr ⟨n,nw,ft⟩
    have subCut {s v : M.Domain} (hc : M.IsRestrictionOf I s v n) : M.MemberSubset s v := by
      intro p hp
      obtain ⟨i,j,hpij⟩ := hc.1 p hp
      obtain ⟨q,hq,hqv⟩ := ((hc.2 i j).mp ⟨p,hpij,hp⟩).2
      exact I.unique hq hpij ▸ hqv
    obtain ⟨s,sT,sx,cover⟩ := cont.2 x y₀ t₀ xy₀ t₀T (subCut cut₀)
    obtain ⟨e,he,ew⟩ := basis.reals.1.1.1
    have ef : M.IsSetFunctionFromTo I e e b.w :=
      ⟨(Structure.IsSequenceOfLength.empty I he).2.1,(Structure.IsSequenceOfLength.empty I he).2.2,
        fun i hi => (he i hi).elim⟩
    refine ⟨s,sT,t,tT,e,(basis.finite e).mpr ⟨e,ew,ef⟩,
      sx,subCut cut,(fun v hv => (he v hv).elim),?_⟩
    intro x' x'R y' y'R z' z'R ss tt _ h
    have xy' := (tri x'R y'R z'R).mp h
    have f' := (basis.reals.2 y').mp y'R
    have left : M.PairMember I i a₀ y' := by
      have p : M.PairMember I i a₀ t₀ := (cut₀.2 i a₀).mpr ⟨ni.predecessor_mem,ia₀⟩
      obtain ⟨r,hr,rp⟩ := p
      exact ⟨r,hr,cover x' y' xy' ss r rp⟩
    have right : M.PairMember I i a y' := by
      have p : M.PairMember I i a t := (cut.2 i a).mpr ⟨ni.predecessor_mem,ia⟩
      obtain ⟨r,hr,rp⟩ := p
      exact ⟨r,hr,tt r rp⟩
    exact ne (f'.1.2 i a₀ a left right)
  obtain ⟨c,cR,read⟩ := code_closed basis closed
  exact ⟨c,cR,fun x xr y yr z zr => (read x xr y yr z zr).trans (tri xr yr zr)⟩

open YesMetaZFC.SetTheory.Internal

omit Z in
private noncomputable def wadgePreimageRule : Formula 1 10 :=
  .existsMem (.bound 3) (.conj (.mem .newest (.bound 2))
    (decodes_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10)
      (.bound 3) (.bound 1) .newest .newest))

omit Z in
private theorem wadgePreimageRule_closed : wadgePreimageRule.FreeClosed :=
  (Formula.existsMem_freeClosed ..).mpr ⟨rfl,⟨⟨rfl,rfl⟩,decodes_m_freeClosed _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩

omit Z in
private theorem wadgePreimageRule_delta : wadgePreimageRule.IsDelta0 :=
  .existsMem _ (.conj (.mem _ _) (decodes_delta ..))

omit Z in
private def wadgeRuleEnv {N : Structure.{u}} (x A c R : N.Domain) (b : Basis N) : Env N 10 :=
  ⟨fun i => [x,A,c,R,b.w,b.T,b.U,b.V,b.E,b.d].get i,fun _ => R⟩

omit Z in
private def wadgeSepEnv {N : Structure.{u}} (P R c A : N.Domain) (b : Basis N) : Env N 10 :=
  ⟨fun i => [P,R,c,A,b.w,b.T,b.U,b.V,b.E,b.d].get i,fun _ => R⟩

omit Z in
private def wadgeSepArgs : Fin 10 → Term 12 :=
  fun i => [.newest,.bound 5,.bound 4,.bound 3,.bound 6,.bound 7,.bound 8,.bound 9,.bound 10,.bound 11].get i

omit Z in
private noncomputable def wadgeSepFormula : Formula 1 10 :=
  .existsMem .newest (.forallMem (.bound 2) (.iff (.mem .newest (.bound 1))
    (wadgePreimageRule.bind wadgeSepArgs)))

omit Z in
private theorem wadgeSep_closed : wadgeSepFormula.FreeClosed := by
  have bind : (wadgePreimageRule.bind wadgeSepArgs).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed wadgeSepArgs
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))))) _).mpr wadgePreimageRule_closed
  exact (Formula.existsMem_freeClosed ..).mpr
    ⟨rfl,(Formula.forallMem_freeClosed ..).mpr ⟨rfl,⟨⟨rfl,rfl⟩,bind⟩⟩⟩

omit Z in
private theorem wadgeSep_sat {N : Structure.{u}} (P R c A : N.Domain) (b : Basis N) :
    Formula.satisfies (wadgeSepEnv P R c A b) wadgeSepFormula ↔
      ∃ Y, N.mem Y P ∧ ∀ y, N.mem y R → (N.mem y Y ↔ Formula.satisfies (wadgeRuleEnv y A c R b) wadgePreimageRule) := by
  simp only [wadgeSepFormula, Formula.satisfies_existsMem_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff]
  change (∃ Y, N.mem Y P ∧ ∀ y, N.mem y R →
    (N.mem y Y ↔ Formula.satisfies (((wadgeSepEnv P R c A b).push Y).push y)
      (wadgePreimageRule.bind wadgeSepArgs))) ↔ _
  apply exists_congr
  intro Y
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  apply iff_congr Iff.rfl
  rw [Formula.satisfies_bind]
  exact Formula.closed_env_l wadgePreimageRule wadgePreimageRule_closed
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))))))

private theorem wadgeRule_sat {x A c R : M.Domain} {b : Basis M} :
    Formula.satisfies (wadgeRuleEnv x A c R b) wadgePreimageRule ↔
      ∃ y, M.mem y R ∧ M.mem y A ∧ Read b c x y y := by
  simp only [wadgePreimageRule, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, decodes_sat_l Z.1]
  rfl

omit Z in
private theorem wadgeRule_image {X : M.Domain} (trX : M.TransitiveSet X)
    (ne : Nonempty {x : M.Domain // M.mem x X})
    (x A c R : (rt_model_l X ne).Domain) (b : Basis (rt_model_l X ne)) :
    Formula.satisfies (wadgeRuleEnv x A c R b) wadgePreimageRule ↔
      Formula.satisfies (wadgeRuleEnv x.val A.val c.val R.val (b.map Subtype.val)) wadgePreimageRule := by
  exact (rt_model_delta_l trX ne wadgePreimageRule_delta (wadgeRuleEnv x A c R b)).trans
    (Formula.closed_env_l wadgePreimageRule wadgePreimageRule_closed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))))))

/-- The actual collapsed pointclass is closed under every ordinary
continuous Baire preimage, once a single valid countable basis is
fixed by the embedding. No abstract real-decoder hypothesis is used. -/
theorem powerset_trace_continuous_preimages {ω R U B d e T V j P Γ A f : M.Domain} {b : Basis M}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I d U T)
    (elem : Smap_d I ω e d B U j)
    (powerset : M.IsPowerSetOf P R) (pΓ : M.PairMember I Γ P j)
    (RR : M.PairMember I R R j) (aA : M.PairMember I A A j)
    (rfix : ∀ r, M.mem r R → M.PairMember I r r j)
    (basis : b.Valid Z R)
    (fixed : ∀ t, t = b.w ∨ t = b.T ∨ t = b.U ∨ t = b.V ∨ t = b.E ∨ t = b.d → M.PairMember I t t j)
    (cont : Cont_d I b.T R f) :
    ∃ Y, M.mem Y Γ ∧ Ip_d I R f A Y := by
  obtain ⟨c,cR,code⟩ := continuous_baire_graph_real_code Z basis cont
  have cc := rfix c cR
  have xB {x y} (xy : M.PairMember I x y j) := elem.1.1.input_mem_of_pairMember xy
  have yU {x y} (xy : M.PairMember I x y j) := elem.1.1.output_mem_of_pairMember xy
  let nb : Nonempty {x // M.mem x B} := ⟨⟨Γ,xB pΓ⟩⟩
  let nu : Nonempty {x // M.mem x U} := ⟨⟨P,yU pΓ⟩⟩
  let cB : (rt_model_l B nb).Domain := ⟨c,xB cc⟩
  let RB : (rt_model_l B nb).Domain := ⟨R,xB RR⟩
  let AB : (rt_model_l B nb).Domain := ⟨A,xB aA⟩
  let GB : (rt_model_l B nb).Domain := ⟨Γ,xB pΓ⟩
  let cU : (rt_model_l U nu).Domain := ⟨c,yU cc⟩
  let RU : (rt_model_l U nu).Domain := ⟨R,yU RR⟩
  let AU : (rt_model_l U nu).Domain := ⟨A,yU aA⟩
  let PU : (rt_model_l U nu).Domain := ⟨P,yU pΓ⟩
  have bw := fixed b.w (.inl rfl)
  have bT := fixed b.T (.inr (.inl rfl))
  have bU := fixed b.U (.inr (.inr (.inl rfl)))
  have bV := fixed b.V (.inr (.inr (.inr (.inl rfl))))
  have bE := fixed b.E (.inr (.inr (.inr (.inr (.inl rfl)))))
  have bd := fixed b.d (.inr (.inr (.inr (.inr (.inr rfl)))))
  let bB : Basis (rt_model_l B nb) :=
    ⟨⟨b.w,xB bw⟩,⟨b.T,xB bT⟩,⟨b.U,xB bU⟩,⟨b.V,xB bV⟩,⟨b.E,xB bE⟩,⟨b.d,xB bd⟩⟩
  let bU' : Basis (rt_model_l U nu) :=
    ⟨⟨b.w,yU bw⟩,⟨b.T,yU bT⟩,⟨b.U,yU bU⟩,⟨b.V,yU bV⟩,⟨b.E,yU bE⟩,⟨b.d,yU bd⟩⟩
  let ρ := wadgeSepEnv GB RB cB AB bB
  let η := wadgeSepEnv PU RU cU AU bU'
  have hs (i : Fin 10) : M.PairMember I (ρ.bound i).val (η.bound i).val j := by
    exact Fin.cases pΓ (Fin.cases RR (Fin.cases cc (Fin.cases aA (Fin.cases bw
      (Fin.cases bT (Fin.cases bU (Fin.cases bV (Fin.cases bE (Fin.cases bd (fun i => i.elim0)))))))))) i
  have trans := (smem_formula_l I source nb _ ρ).trans
    ((smap_source_l I Z hω source.1 target.1 elem wadgeSepFormula wadgeSep_closed
      ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ hs).trans (smem_formula_l I target nu _ η).symm)
  obtain ⟨Y,hy⟩ := ip_exists_l I Z R f A
  have YP := (powerset Y).mpr (fun y h => ((hy y).mp h).1)
  have enc (x : M.Domain) (xR : M.mem x R) :
      (∃ y, M.PairMember I x y f ∧ M.mem y A) ↔
      Formula.satisfies (wadgeRuleEnv x A c R b) wadgePreimageRule := by
    apply Iff.trans ?_ (wadgeRule_sat Z).symm
    exact ⟨fun ⟨y,xy,yA⟩ => ⟨y,cont.1.output_mem_of_pairMember xy,yA,
      (code x xR y (cont.1.output_mem_of_pairMember xy) y (cont.1.output_mem_of_pairMember xy)).mpr xy⟩,
      fun ⟨y,yr,ya,rd⟩ => ⟨y,(code x xR y yr y yr).mp rd,ya⟩⟩
  have hU : Formula.satisfies η wadgeSepFormula := by
    apply (wadgeSep_sat PU RU cU AU bU').mpr
    refine ⟨⟨Y,trU P (yU pΓ) Y YP⟩,YP,fun x xR => (hy x.val).trans ((and_iff_right xR).trans ?_)⟩
    exact (enc x.val xR).trans (wadgeRule_image trU nu x AU cU RU bU').symm
  obtain ⟨Q,QΓ,rule⟩ := (wadgeSep_sat GB RB cB AB bB).mp (trans.mpr hU)
  have qsub (y : M.Domain) (yQ : M.mem y Q.val) : M.mem y R := by
    have yB := trB Q.val Q.property y yQ
    obtain ⟨y',_,yy⟩ := elem.1.1.2.2 y yB
    obtain ⟨Q',_,Qq⟩ := elem.1.1.2.2 Q.val Q.property
    have Q'p := (elem.member_l I Z hω source target Qq pΓ).mp QΓ
    have y'Q' := (elem.member_l I Z hω source target yy Qq).mp yQ
    exact (elem.member_l I Z hω source target yy RR).mpr ((powerset Q').mp Q'p y' y'Q')
  refine ⟨Q.val,QΓ,fun x => ⟨?_,?_⟩⟩
  · intro hx
    have xR := qsub x hx
    let xb : (rt_model_l B nb).Domain := ⟨x,trB R (xB RR) x xR⟩
    exact ⟨xR,(enc x xR).mpr ((wadgeRule_image trB nb xb AB cB RB bB).mp ((rule xb xR).mp hx))⟩
  · rintro ⟨xR,law⟩
    let xb : (rt_model_l B nb).Domain := ⟨x,trB R (xB RR) x xR⟩
    exact (rule xb xR).mpr ((wadgeRule_image trB nb xb AB cB RB bB).mpr ((enc x xR).mp law))

/-- The concrete fixed-basis premise is discharged by an actual
countable transitive carrier in the collapsed source. -/
theorem powerset_trace_wadge_preimage_of_countable_basis
    {ω R U B d e T V j P Γ A f C ι : M.Domain} {b : Basis M}
    (hω : M.IsOmega ω) (trU : M.TransitiveSet U) (trB : M.TransitiveSet B)
    (source : Smem_d I e B V) (target : Smem_d I d U T)
    (elem : Smap_d I ω e d B U j)
    (powerset : M.IsPowerSetOf P R) (pΓ : M.PairMember I Γ P j)
    (RR : M.PairMember I R R j) (aA : M.PairMember I A A j)
    (rfix : ∀ r, M.mem r R → M.PairMember I r r j)
    (basis : b.Valid Z R) (wB : M.mem ω B) (cB : M.mem C B)
    (cTr : M.TransitiveSet C) (iB : M.mem ι B) (count : M.IsSetInjectionFromTo I ι C ω)
    (carried : M.mem b.w C ∧ M.mem b.T C ∧ M.mem b.U C ∧ M.mem b.V C ∧ M.mem b.E C ∧ M.mem b.d C)
    (cont : Cont_d I b.T R f) : ∃ Y, M.mem Y Γ ∧ Ip_d I R f A Y := by
  have fixed := (elem.countable_fixed_l Z hω trB trU source target wB cB cTr iB count).2.1
  apply powerset_trace_continuous_preimages Z hω trU trB source target elem powerset pΓ RR aA
    rfix basis ?_ cont
  intro t ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixed b.w carried.1
  · exact fixed b.T carried.2.1
  · exact fixed b.U carried.2.2.1
  · exact fixed b.V carried.2.2.2.1
  · exact fixed b.E carried.2.2.2.2.1
  · exact fixed b.d carried.2.2.2.2.2

end UltimateL.Intro.Remark44.Bounded

