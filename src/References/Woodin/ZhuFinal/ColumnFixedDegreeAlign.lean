import ColumnFixedConstOrdinalImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

structure FixedDegreeAligned (D R V X H Q h B t tStar : M.Domain) : Prop where
  const_real : ∀ y,M.mem y V→M.mem y R→∃ f,M.mem f X∧FactorConst (M:=M) D y f∧FactorValue (factorId M) Q h f y
  old_real : ∀ y,M.mem y B→M.mem y R→M.mem y V
  seed_value : ∃ f,M.mem f X∧FactorConst (M:=M) D t f∧FactorValue (factorId M) Q h f tStar

theorem fixed_degree_align {w R S D H V X Q h B o p x γ Y I δ k U t tStar : M.Domain}
    (real : Baire_d J w R)
    (deg : RelDegreeSpace R S D) (martin : RelMartin R S D H)
    (ultra : Maximal_d (ℳ:=M) D H) (cc : Cc_d w D H)
    (space : M.IsFunctionSpace J X D V) (tr : M.TransitiveSet V) (od : ∀ a,M.mem a V→Ob_d p a)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (ov : M.mem o V) (og : M.mem o γ) (oγ : M.IsOrdinal γ) (sg : M.MemberSubset S γ)
    (wV : M.mem w V) (sV : M.mem S V) (xV : M.mem x V) (γV : M.mem γ V) (tV : M.mem t V)
    (xr : M.mem x R)
    (tab : VpRankTable Z R S γ Y I δ k) (code : VpCodeImage (M:=M) R S I δ k U)
    (ts : FactorFiniteSeed (M:=M) S x γ t) (tstar : FactorFiniteSeed (M:=M) U x δ tStar) :
    FixedDegreeAligned (M:=M) D R V X H Q h B t tStar := by
  obtain ⟨fw,wx,wconst⟩ := fixed_const_section Z wV space
  obtain ⟨L,lf,nconst⟩ := fixed_const_table Z (fun a aw=>tr w wV a aw) space
  obtain ⟨W,WB,wv⟩ := read.total fw wx
  obtain ⟨ww,nvals⟩ := fixed_omega_alignment Z ultra cc (real.1.isOrdinal K) read wv wconst lf nconst
  subst W
  have eval_real {g b} (gv : FactorValue (factorId M) Q h g b) :=
    fixed_baire_value Z real ultra space tr ov od read wv wconst lf nconst nvals gv
  have cr y (yv : M.mem y V) (yr : M.mem y R) :
      ∃ f,M.mem f X ∧ FactorConst (M:=M) D y f ∧ FactorValue (factorId M) Q h f y := by
    obtain ⟨f,fx,fc⟩ := fixed_const_section Z yv space
    obtain ⟨b,bB,fv⟩ := read.total f fx
    have r := eval_real fv
    have hit d (dd : M.mem d D) := (factor_const_read Z fc d y).mpr ⟨dd,rfl⟩
    have br := r.1.mpr ⟨D,ultra.1.2.1,fun d dd=>⟨y,hit d dd,yr⟩⟩
    have eq := fixed_baire_literal Z real ultra space fx read yr ultra.1.2.1 hit br r.2
    exact ⟨f,fx,fc,eq ▸ fv⟩
  have old y (yb : M.mem y B) (yr : M.mem y R) : M.mem y V := by
    obtain ⟨g,gX,gy⟩ := read.onto y yb
    have r := eval_real gy
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    exact fixed_baire_old Z real ultra cc space gX read xr yf (r.1.mp yf) r.2
  obtain ⟨fs,sx,sc⟩ := fixed_const_section Z sV space
  obtain ⟨fγ,γx,γc⟩ := fixed_const_section Z γV space
  obtain ⟨ft,tx,tc⟩ := fixed_const_section Z tV space
  obtain ⟨fx,xx,xc,xv⟩ := cr x xV xr
  obtain ⟨s,sB,sv⟩ := read.total fs sx
  obtain ⟨d,dB,dv⟩ := read.total fγ γx
  obtain ⟨t',tB,tv⟩ := read.total ft tx
  obtain ⟨F,Qr,fspace,rf,rs,rk,rr⟩ := fixed_degree_rank_map Z deg martin ultra tab
  have YX := fixed_ordinal_sections Z (fun a ag=>tr γ γV a ag) space fspace
  have ss := fixed_code_image Z deg martin ultra space fspace oγ og YX sg read sv sc tab.ordinal rf rs rr tab rk code
  subst s
  have dd := fixed_const_ordinal_image Z ultra space fspace oγ og YX read dv γc tab.ordinal rf rs rr
  subst d
  let φ : Formula 1 4 := factorFiniteSeed_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : φ.FreeClosed := by decide
  have seed' := (fixed_los_native4 Z ultra space tr ov od read sv xv dv tv (φ:=φ) (factorFiniteSeed_delta ..) cl
    (A:=fun s x g t=>FactorFiniteSeed (M:=M) s x g t) (C:=fun s x g t=>FactorFiniteSeed (M:=M) s x g t)
    (fun ρ=>factorFiniteSeed_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (fun ρ=>factorFiniteSeed_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))).mp ⟨D,ultra.1.2.1,fun a ad=>⟨S,x,γ,t,
      (factor_const_read Z sc a S).mpr ⟨ad,rfl⟩,(factor_const_read Z xc a x).mpr ⟨ad,rfl⟩,
      (factor_const_read Z γc a γ).mpr ⟨ad,rfl⟩,(factor_const_read Z tc a t).mpr ⟨ad,rfl⟩,ts⟩⟩
  exact ⟨cr,old,ft,tx,tc,(finite_seed_unique Z seed' tstar) ▸ tv⟩

#print axioms fixed_degree_align
end UltimateL.RouteCol
