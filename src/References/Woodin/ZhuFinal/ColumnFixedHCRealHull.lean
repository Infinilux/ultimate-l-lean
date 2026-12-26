import ColumnFixedHCSeedFinite
import UltimateL_WoodinGHNativeJensenReadyAboveOmega
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

/-- True countable collapse of the original actual Ready carrier
under ZF+DC, including the original marker and all selected old
real names. The real object of the collapse is precisely the old
reals belonging to the hull, not all ambient reals. -/
theorem countable_fixed_real_seed_ready_hull_dc {w R H T S x B₀ : M.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w)
    (ar₀ : M.MemberSubset B₀ R) (seed : Seed (M:=M) B₀ R S)
    (hr : M.MemberSubset H R) (hc : M.CardinalLessOrEqual I H w)
    (xh : M.mem x H) (tr : M.TransitiveSet T) (rT : M.mem R T)
    (sT : M.mem S T) (ready : GhReadyAt (M:=M) S T sT)
    (root : GhNativeRootDecoder (M:=M) T x decode) :
    ∃B R' S' X F A',M.TransitiveSet B∧HCActual (M:=M) w B∧
      Seed (M:=M) A' R' S'∧M.MemberSubset A' R'∧M.mem w B∧
      (∀r,M.mem r R' ↔ M.mem r B∧Fn0_d w w r)∧
      M.MemberSubset H R'∧M.MemberSubset R' R∧M.mem R' B∧
      (∀r,M.mem r R'↔M.mem r R∧M.mem r X)∧Mc_iso_d X B F∧
      Rd_entry_d R R' F∧Rd_entry_d S S' F∧
      (∃sB : M.mem S' B,GhReadyAt (M:=M) S' B sB)∧
      GhNativeRootDecoder (M:=M) B x decode := by
  obtain ⟨p₀,cert⟩ := vp_finite_seed_exists Z real ar₀ seed
  have pt : M.mem p₀ T := tr S sT p₀ cert.1
  have aT : M.mem B₀ T := tr p₀ pt B₀ cert.2.2.1
  obtain ⟨β,lim,lev,_,_⟩ := gh_ready_limit Z tr sT ready
  have wT := gh_omega_mem_rud_of_all_reals Z real (fun r rr=>tr R rT r rr)
    (plain_jensen_limit_rud Z lim lev)
  obtain ⟨U,ut,uc,hu,all⟩ := counted_real_marker_enclosure_zf Z real hr hc
  obtain ⟨A,ar⟩ := KP.intersection_exists_d K U T
  have at' : M.TransitiveSet A := fun a aa b ba=>(ar b).mpr
    ⟨ut a ((ar a).mp aa).1 b ba,tr a ((ar a).mp aa).2 b ba⟩
  have ac : M.CardinalLessOrEqual I A w := by
    obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (fun a aa=>((ar a).mp aa).1)
    obtain ⟨g,gg⟩ := uc
    exact ZF.exists_compositionInjection Z I ff gg
  have hA : M.MemberSubset H A := fun a ah=>(ar a).mpr ⟨hu a ah,tr R rT a (hr a ah)⟩
  have rA r (rr : M.mem r R) : M.MemberSubset r A := fun z zr=>(ar z).mpr
    ⟨all r rr z zr,tr r (tr R rT r rr) z zr⟩
  obtain ⟨A₀,a₀⟩ := KP.exists_insert K A R
  obtain ⟨P,p⟩ := KP.exists_insert K A₀ S
  have aP : M.MemberSubset A P := fun z za=>(p z).mpr (.inl ((a₀ z).mpr (.inl za)))
  have rP := (p R).mpr (.inl ((a₀ R).mpr (.inr rfl)))
  have sP := (p S).mpr (.inr rfl)
  have pT : M.MemberSubset P T := fun z zp=>((p z).mp zp).elim
    (fun za=>((a₀ z).mp za).elim (fun zz=>((ar z).mp zz).2) (fun eq=>eq.symm ▸ rT))
    (fun eq=>eq.symm ▸ sT)
  have pc := ZF.countable_insert_l I Z real.1 (ZF.countable_insert_l I Z real.1 ac a₀) p
  have xT := tr R rT x (hr x xh)
  obtain ⟨c,R₀,sm,rr⟩ := smdl_membership_l I Z ⟨x,xT⟩
  obtain ⟨P₁,p₁⟩ := KP.exists_insert K P B₀
  obtain ⟨P₂,p₂⟩ := KP.exists_insert K P₁ p₀
  have inP z (zp : M.mem z P) : M.mem z P₂ := (p₂ z).mpr (.inl ((p₁ z).mpr (.inl zp)))
  have p₂T : M.MemberSubset P₂ T := fun z zp=>((p₂ z).mp zp).elim
    (fun za=>((p₁ z).mp za).elim (pT z) (fun eq=>eq.symm ▸ aT))
    (fun eq=>eq.symm ▸ pt)
  have p₂c := ZF.countable_insert_l I Z real.1 (ZF.countable_insert_l I Z real.1 pc p₁) p₂
  obtain ⟨P₃,p₃⟩ := KP.exists_insert K P₂ w
  have p₃T : M.MemberSubset P₃ T := fun z zp=>((p₃ z).mp zp).elim (p₂T z) (fun eq=>eq.symm ▸ wT)
  have p₃c := ZF.countable_insert_l I Z real.1 p₂c p₃
  obtain ⟨X,d,Q,p₃x,xc,hs,elem⟩ := countable_elementary_hull_dc Z real.1 dc sm xT p₃T p₃c
  have p₂x z (zp : M.mem z P₂) : M.mem z X := p₃x z ((p₃ z).mpr (.inl zp))
  have px z (zp : M.mem z P) : M.mem z X := p₂x z (inP z zp)
  obtain ⟨B,F,j,e,V,bt,mc,jj,inv,bsm,map⟩ := selem_collapse_l Z real.1 tr ⟨sm,rr⟩ hs elem
  have ax : M.MemberSubset A X := fun z za=>px z (aP z za)
  have fixed r (rr : M.mem r R) (rx : M.mem r X) : Rd_entry_d r r F := by
    obtain ⟨z,zb,rz⟩ := mc.function.2.1 r rx
    have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) at' ax (rA r rr)
      (mc.toMc_map_d.canonical_l (ZF.models_kpi_l Z) bt rz)
    exact eq.symm ▸ rz
  have wx := p₃x w ((p₃ w).mpr (.inr rfl))
  obtain ⟨wo,wb₀,wF⟩ := mc.function.2.1 w wx
  have wnA : M.MemberSubset w A := by
    obtain ⟨i,ii⟩ := ZF.exists_identityBijection Z I w
    have iR := (real.2 i).mpr ii.1.1
    intro n nw
    obtain ⟨z,pair⟩ := (ii.1.1.2.1 n).mp nw
    obtain ⟨t,pt,ti⟩ := pair
    obtain ⟨v,v',vi,vij,read⟩ := pt
    exact at' v (at' t (rA i iR t ti) v ((read v).mpr (.inl rfl))) n ((vi n).mpr rfl)
  have wEq := mc_fixed_subset_l (ZF.models_kpi_l Z) at' ax wnA
    (mc.toMc_map_d.canonical_l (ZF.models_kpi_l Z) bt wF)
  have wB : M.mem w B := wEq ▸ wb₀
  have wfix : Rd_entry_d w w F := wEq ▸ wF
  obtain ⟨R',rb,rf⟩ := mc.function.2.1 R (px R rP)
  obtain ⟨S',sb,sf⟩ := mc.function.2.1 S (px S sP)
  have realread z : M.mem z R'↔M.mem z R∧M.mem z X := by
    constructor
    · intro zr
      obtain ⟨r,rz⟩ := mc.onto z (bt R' rb z zr)
      have rR := (mc.member r R z R' rz rf).mpr zr
      have rX := (fn0_function_l K mc.function).input_mem_of_pairMember rz
      have eq := (fn0_function_l K mc.function).1.2 r z r rz (fixed r rR rX)
      exact eq ▸ ⟨rR,rX⟩
    · rintro ⟨zr,zx⟩
      exact (mc.member z R z R' (fixed z zr zx) rf).mp zr
  have ownReal j₀ : M.mem j₀ R' ↔ M.mem j₀ B∧Fn0_d w w j₀ := by
    constructor
    · intro jR
      exact ⟨bt R' rb j₀ jR,fn0_of_function_l K ((real.2 j₀).mp ((realread j₀).mp jR).1)⟩
    · rintro ⟨jB,jFn⟩
      obtain ⟨u,uj⟩ := mc.onto j₀ jB
      have uX := (fn0_function_l K mc.function).input_mem_of_pairMember uj
      have uT := hs.subset u uX
      let nb : Nonempty {z // M.mem z B} := ⟨⟨w,wB⟩⟩
      let nt : Nonempty {z // M.mem z T} := ⟨⟨w,wT⟩⟩
      let ξ : Env (rt_model_l B nb) 2 := ⟨fun i=>[⟨w,wB⟩,⟨j₀,jB⟩].get i,fun _=>⟨w,wB⟩⟩
      let τ : Env (rt_model_l T nt) 2 := ⟨fun i=>[⟨w,wT⟩,⟨u,uT⟩].get i,fun _=>⟨w,wT⟩⟩
      let φ := fn0_m (.bound 0 : Term 2) (.bound 0) (.bound 1)
      have φc : φ.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
      have satB : Formula.satisfies ξ φ := by
        apply (rt_model_delta_l bt nb (fn0_delta_l (.bound 0) (.bound 0) (.bound 1)) ξ).mpr
        apply (fn0_sat_l Z.1 _ _ _ _).mpr
        exact jFn
      have mv : ∀ i : Fin 2,M.PairMember I (ξ.bound i).val (τ.bound i).val j :=
        Fin.cases ((inv w w).mpr wfix) (Fin.cases ((inv u j₀).mpr uj) (fun i=>i.elim0))
      have equiv := (smem_formula_l I bsm nb φ ξ).trans
        ((smap_source_l I Z real.1 bsm.1 sm map φ φc
          ⟨ξ.bound,ξ.free⟩ ⟨τ.bound,τ.free⟩ mv).trans (smem_formula_l I ⟨sm,rr⟩ nt φ τ).symm)
      have fnU : Fn0_d w w u := (fn0_sat_l Z.1 _ _ _ _).mp
        ((rt_model_delta_l tr nt (fn0_delta_l (.bound 0) (.bound 0) (.bound 1)) τ).mp (equiv.mp satB))
      have uR := (real.2 u).mpr (fn0_function_l K fnU)
      exact (mc.member u R j₀ R' uj rf).mp uR
  have hb : M.MemberSubset H R' := fun z zh=>(realread z).mpr ⟨hr z zh,ax z (hA z zh)⟩
  have xb := bt R' rb x (hb x xh)
  have xx := (inv x x).mpr (fixed x (hr x xh) (ax x (hA x xh)))
  let neB : Nonempty {z // M.mem z B} := ⟨⟨x,xb⟩⟩
  let neT : Nonempty {z // M.mem z T} := ⟨⟨x,xT⟩⟩
  let ρ : Env (rt_model_l B neB) 1 := ⟨fun _=>⟨x,xb⟩,fun _=>⟨x,xb⟩⟩
  let η : Env (rt_model_l T neT) 1 := ⟨fun _=>⟨x,xT⟩,fun _=>⟨x,xT⟩⟩
  let ρ' : Env (smdl_structure_l I (R:=V) bsm.1.2.1) 1 := ⟨ρ.bound,ρ.free⟩
  let η' : Env (smdl_structure_l I (R:=R₀) sm.2.1) 1 := ⟨η.bound,η.free⟩
  have eq := (smem_formula_l I bsm neB (gh_raw_od_m decode) ρ).trans
    ((smap_source_l I Z real.1 bsm.1 sm map (gh_raw_od_m decode) (gh_raw_od_closed decode decode_closed) ρ' η'
      (fun _=>xx)).trans ((smem_formula_l I ⟨sm,rr⟩ neT (gh_raw_od_m decode) η).symm))
  obtain ⟨hx,truth⟩ := root
  have rootB : GhNativeRootDecoder (M:=M) B x decode := ⟨xb,eq.mpr truth⟩
  let nB : Nonempty {z // M.mem z B} := ⟨⟨S',sb⟩⟩
  let nT : Nonempty {z // M.mem z T} := ⟨⟨S,sT⟩⟩
  let ρS : Env (rt_model_l B nB) 1 := ⟨fun _=>⟨S',sb⟩,fun _=>⟨S',sb⟩⟩
  let ηS : Env (rt_model_l T nT) 1 := ⟨fun _=>⟨S,sT⟩,fun _=>⟨S,sT⟩⟩
  let ψ := ghReady_m (.newest : Term 1)
  have ψc := ghReady_m_freeClosed (.newest : Term 1) rfl
  have eqS := (smem_formula_l I bsm nB ψ ρS).trans
    ((smap_source_l I Z real.1 bsm.1 sm map ψ ψc
      ⟨ρS.bound,ρS.free⟩ ⟨ηS.bound,ηS.free⟩ (fun _=>(inv S S').mpr sf)).trans
      (smem_formula_l I ⟨sm,rr⟩ nT ψ ηS).symm)
  have readyB : GhReadyAt (M:=M) S' B sb := (ghReady_sat_l (rt_model_ext_l Z.1 bt nB) ρS .newest).mp
    (eqS.mpr ((ghReady_sat_l (rt_model_ext_l Z.1 tr nT) ηS .newest).mpr ready))
  obtain ⟨A',ab,af⟩ := mc.function.2.1 B₀ (p₂x B₀ ((p₂ B₀).mpr (.inl ((p₁ B₀).mpr (.inr rfl)))))
  obtain ⟨p',pb,pf⟩ := mc.function.2.1 p₀ (p₂x p₀ ((p₂ p₀).mpr (.inr rfl)))
  let ν : Env (rt_model_l B nB) 4 := ⟨fun i=>[⟨A',ab⟩,⟨R',rb⟩,⟨S',sb⟩,⟨p',pb⟩].get i,fun _=>⟨S',sb⟩⟩
  let νT : Env (rt_model_l T nT) 4 := ⟨fun i=>[⟨B₀,aT⟩,⟨R,rT⟩,⟨S,sT⟩,⟨p₀,pt⟩].get i,fun _=>⟨S,sT⟩⟩
  let ψ' := vpFiniteSeed_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have ψ'c : ψ'.FreeClosed := vpFiniteSeed_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have inT : Formula.satisfies νT ψ' := by
    apply (rt_model_delta_l tr nT (vpFiniteSeed_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3)) νT).mpr
    apply (vpFiniteSeed_sat_l Z Z _ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr
    exact cert
  have mapV : ∀ i : Fin 4, M.PairMember I (ν.bound i).val (νT.bound i).val j := Fin.cases ((inv B₀ A').mpr af) (Fin.cases ((inv R R').mpr rf)
    (Fin.cases ((inv S S').mpr sf) (Fin.cases ((inv p₀ p').mpr pf) (fun j=>j.elim0))))
  have eqV := (smem_formula_l I bsm nB ψ' ν).trans
    ((smap_source_l I Z real.1 bsm.1 sm map ψ' ψ'c
      ⟨ν.bound,ν.free⟩ ⟨νT.bound,νT.free⟩ mapV).trans
      (smem_formula_l I ⟨sm,rr⟩ nT ψ' νT).symm)
  have outB := (rt_model_delta_l bt nB (vpFiniteSeed_delta (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ν).mp (eqV.mpr inT)
  have cert' := (vpFiniteSeed_sat_l Z Z (image_env_l (Subtype.val : (rt_model_l B nB).Domain → M.Domain) ν) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp outB
  obtain ⟨seed',sub'⟩ := vp_finite_seed_sound cert'
  obtain ⟨i,ii⟩ := xc
  have ji := jj.1
  obtain ⟨h,hh⟩ := ZF.exists_compositionInjection Z I ji ii
  obtain ⟨Y,yr⟩ := KP.exists_insert K B B
  have yt : M.TransitiveSet Y := by
    intro a ay z za
    exact (yr z).mpr (.inl (((yr a).mp ay).elim (fun ab=>bt a ab z za) (fun e=>e ▸ za)))
  obtain ⟨k,kk⟩ := ZF.countable_insert_l I Z real.1 ⟨h,hh⟩ yr
  have hcB : HCActual (M:=M) w B := ⟨Y,k,yt,(yr B).mpr (.inr rfl),fn0_of_function_l K kk.1,fun a _ b _ i _ ai bi=>kk.2 a b i ai bi⟩
  exact ⟨B,R',S',X,F,A',bt,hcB,seed',sub',wB,ownReal,hb,fun z zR=>((realread z).mp zR).1,rb,realread,mc,rf,sf,⟨sb,readyB⟩,rootB⟩

#print axioms countable_fixed_real_seed_ready_hull_dc
end UltimateL.RouteCol
