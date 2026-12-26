import UltimateL_WoodinGHLocalLimitBasis

/-! Check the converse of the local limit test. For an arbitrary set
of reals, one captured point already gives a singleton labelling.
This determines exactly what the proposed local condition costs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C
local_alias "J" => pairs C

def GhLocalPiece (w R Γ O : V.Domain) : Prop :=
  ∃ P G s, GhLabelledPiece C w R Γ O P G s ∧
    ∀ h q x, GhLabelLimit C w R P G h q x → V.MemberSubset s q → V.mem x O

theorem gh_capture_of_local_piece {w R Γ O : V.Domain} (real : Baire_d J w R)
    (localPiece : GhLocalPiece C w R Γ O) :
    ∃ x, V.mem x O ∧ RealCapture D R Γ x := by
  obtain ⟨P,G,s,piece,closed⟩ := localPiece
  obtain ⟨δ,ord,prod⟩ := piece.alphabet
  obtain ⟨F,T,fs,read,code⟩ := piece.prefixes
  obtain ⟨b,t,n,bt,nw,sf,st⟩ := piece.through
  obtain ⟨h,q,x,cap,sq,limit⟩ := gh_labelled_captured_limit_dense C real ord prod fs
    read code bt nw sf st piece.unique piece.words
  exact ⟨x,closed h q x limit sq,cap⟩

set_option maxHeartbeats 2000000 in
theorem gh_singleton_word {w R Γ x : V.Domain} (real : Baire_d J w R)
    (xr : V.mem x R) (cap : RealCapture D R Γ x) :
    ∃ P F q T, V.IsCartesianProduct J P w w ∧ Fseq_space_d J w P F ∧
      V.IsSetFunctionFromTo J q w P ∧ V.IsLeftFunctionProjection J x q w w ∧
      GhCapturedTree C R Γ T ∧ ∀ u, V.mem u T ↔ V.mem u F ∧ V.MemberSubset u q := by
  obtain ⟨A,S,hA,s,z,rfl⟩ := cap
  let H := relativeHOD D s.transitive
  let W := ZFC.models_zf_l (relativeHOD_zfc D s.transitive)
  let I := kp_pair_l (ZF.modelsKP W)
  let j := relativeHOD_inner D s.transitive
  let e : FullMap H V := ⟨fun a => a.val.val,j.inj,j.full⟩
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have hv' := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP D) hv
  obtain rfl : e.map v = w := hv'.eq_l D.1 real.1
  obtain ⟨p,prod⟩ := ZF.exists_cartesianProduct W I v v
  obtain ⟨f,fs⟩ := ZF.fseq_space_exists_l I W hv p
  let ρ : Env H 2 := ⟨fun i => [v,z].get i,fun _ => v⟩
  have xf := (real.2 z.val.val).mp xr
  have zf : Fn0_d (M := H) v v z := by
    apply (fn0_sat_l W.1 ρ (.bound 0) (.bound 0) (.bound 1)).mp
    apply (delta0_image_l e.map e.inj e.full (fn0_delta_l ..) ρ).mpr
    exact (fn0_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 0) (.bound 1)).mpr
      (fn0_of_function_l (ZF.modelsKP D) xf)
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l W prod zf zf
  obtainₛ t,read := ⟪a ∈ f | a ⊆ q⟫
  have qf : V.IsSetFunctionFromTo J (e.map q) (e.map v) (e.map p) :=
    image_function_l e.map e.inj e.full (fn0_function_l (ZF.modelsKP W) fq)
  refine ⟨e.map p,e.map f,e.map q,e.map t,image_product_l e.map e.inj e.full prod,
    image_fseq_l W D e.map e.inj e.full hv hv' fs,qf,⟨xf,?_⟩,⟨A,S,hA,s,t,rfl⟩,?_⟩
  · have move {a b c} (h : Rd_entry_d (M := H) a b c) :
        Rd_entry_d (M := V) (e.map a) (e.map b) (e.map c) := by
      obtain ⟨y,pr,hy⟩ := h
      exact ⟨e.map y,image_kpair_l e.map e.full pr,e.mem.mpr hy⟩
    have row (i) (hi : V.mem i (e.map v)) :
        ∃ y u, Rd_entry_d i y (e.map z) ∧ Rd_entry_d i u (e.map q) ∧ KPair_d V u y y := by
      obtain ⟨a,ha,rfl⟩ := (e.full v i).mp hi
      obtain ⟨y,_,ay⟩ := zf.2.1 a ha
      obtain ⟨u,pr⟩ := I.total y y
      exact ⟨e.map y,e.map u,move ay,move ((zip a u).mpr ⟨y,y,ay,ay,pr⟩),
        image_kpair_l e.map e.full pr⟩
    intro i y
    constructor
    · intro iy
      obtain ⟨b,u,ib,iu,pr⟩ := row i (xf.input_mem_of_pairMember iy)
      obtain rfl := xf.1.2 i b y ib iy
      exact ⟨u,b,iu,pr⟩
    · rintro ⟨u,c,iu,pr⟩
      obtain ⟨b,a,ib,ia,pa⟩ := row i (qf.input_mem_of_pairMember iu)
      obtain rfl := qf.1.2 i a u ia iu
      exact (kpair_injective_l V pa pr).1 ▸ ib
  · intro u
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := (e.full t u).mp h
      have r := (read a).mp ha
      exact ⟨e.mem.mpr r.1,(image_subset_iff_l e.map e.inj e.full).mpr r.2⟩
    · rintro ⟨h,sub⟩
      obtain ⟨a,ha,rfl⟩ := (e.full f u).mp h
      exact e.mem.mpr ((read a).mpr ⟨ha,(image_subset_iff_l e.map e.inj e.full).mp sub⟩)

set_option maxHeartbeats 1600000 in
theorem gh_local_piece_iff {w R Γ O : V.Domain} (real : Baire_d J w R)
    (sub : V.MemberSubset O R) :
    GhLocalPiece C w R Γ O ↔ ∃ x, V.mem x O ∧ RealCapture D R Γ x := by
  refine ⟨gh_capture_of_local_piece C real,?_⟩
  rintro ⟨x,xo,cap⟩
  obtain ⟨P,F,t,T,prod,fs,tf,left,tree,read⟩ := gh_singleton_word C real (sub x xo) cap
  obtain ⟨a,pr⟩ := (J).total x t
  obtain ⟨G,gg⟩ := KP.exists_pair (ZF.modelsKP D) a a
  have graph (b q) : Rd_entry_d b q G ↔ b = x ∧ q = t := by
    constructor
    · rintro ⟨p,k,hp⟩
      obtain rfl : p = a := or_self_iff.mp ((gg p).mp hp)
      exact kpair_injective_l V k pr
    · rintro ⟨rfl,rfl⟩
      exact ⟨a,pr,(gg a).mpr (.inl rfl)⟩
  have edge := (graph x t).mpr ⟨rfl,rfl⟩
  obtain ⟨n,_,nw⟩ := real.1.1.1
  obtain ⟨s,sf,res,_⟩ := ds_prefix_l J D real.1 tf nw
  refine ⟨P,G,s,⟨⟨w,real.1.isOrdinal (ZF.modelsKP D),prod⟩,⟨F,T,fs,?_,tree⟩,?_,?_,?_,
    ⟨x,t,n,edge,nw,sf,(ds_restrict_iff_l J sf tf.1).mp res⟩⟩,?_⟩
  · intro u
    refine (read u).trans (and_congr_right fun _ => ⟨fun h => ⟨x,t,edge,h⟩,?_⟩)
    rintro ⟨b,q,h,hq⟩
    exact ((graph b q).mp h).2 ▸ hq
  · intro b q h
    exact ((graph b q).mp h).1.symm ▸ xo
  · intro b q r h k
    exact ((graph b q).mp h).2.trans ((graph b r).mp k).2.symm
  · intro b q h
    obtain ⟨rfl,rfl⟩ := (graph b q).mp h
    exact ⟨tf,left⟩
  · rintro h q y ⟨hf,qf,yl,domain,conv⟩ _
    have qt : q = t := by
      apply Fn0_d.ext_l D.1 (fn0_of_function_l (ZF.modelsKP D) qf)
        (fn0_of_function_l (ZF.modelsKP D) tf)
      intro i hi
      obtain ⟨u,_,iu⟩ := qf.2.2 i hi
      obtain ⟨m,mw,event⟩ := conv i u iu
      obtain ⟨j,succ,jw⟩ := real.1.1.2 m mw
      obtain ⟨b,_,jb⟩ := hf.2.2 j jw
      obtain ⟨r,br⟩ := domain j b jb
      have it := event j b r ((succ m).mpr (.inr (fun _ => Iff.rfl))) jb br
      exact ⟨u,iu,((graph b r).mp br).2 ▸ it⟩
    subst q
    have yx : y = x := yl.1.1.1.eq_of_pairMember_iff D.1 left.1.1.1
      (fun i u => (yl.2 i u).trans (left.2 i u).symm)
    exact yx.symm ▸ xo

/-- Neither direction assumes a scale or any homogeneity law. -/
theorem gh_local_limit_basis_iff :
    GhLocalLimitBasis ↔
      ∀ (M : Structure.{0}) (c : M.Models ZFC),
        (∃ f : Nat → M.Domain, Function.Surjective f) → Ultimate (ZFC.models_zf_l c) →
        ∀ w R Γ O, Baire_d (pairs c) w R → TopGamma (M := M) w R Γ →
          M.mem O Γ → (∃ x, M.mem x O) →
          (∀ x, M.mem x O ↔ M.mem x R ∧ ¬ GhFixedPass c w R x) →
          ∃ x, M.mem x O ∧ RealCapture (ZFC.models_zf_l c) R Γ x := by
  constructor
  · intro basis M c cnt u w R Γ O hr top ub ne read
    exact (gh_local_piece_iff c hr ((top O).mp ub).1).mp
      (basis M c cnt u w R Γ O hr top ub ne read)
  · intro hit M c cnt u w R Γ O hr top ub ne read
    exact (gh_local_piece_iff c hr ((top O).mp ub).1).mpr
      (hit M c cnt u w R Γ O hr top ub ne read)

#print axioms gh_local_limit_basis_iff
#print axioms gh_local_piece_iff
#print axioms gh_singleton_word
#print axioms gh_capture_of_local_piece
end UltimateL.Intro.RankMarker
