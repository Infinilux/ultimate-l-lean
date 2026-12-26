import ColumnVpRankTCBase
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "Kπ" => ZF.models_kpi_l Z

/-- The complete growing Jensen-style chart is now a native local
rank model. Every stage is small, and the union's ordinals are exactly
the real Hartogs number. T0 uses the actual local power of omega only. -/
theorem vp_rank_actual_model {w R θ A T Q G J H Pω : M.Domain}
    (real : Baire_d I w R) (th : M.IsHartogsNumber I θ R)
    (af : M.IsSetFunction I A) (ad : M.IsDomainOf I θ A)
    (rows : ∀a f,Rd_entry_d a f A→∀p,M.mem p f→
      ∃y b,M.mem y R∧M.mem b a∧KPair_d M p y b)
    (space : Fseq_space_d I w w T)
    (prod : M.IsCartesianProduct I Q w w) (inj : M.IsSetInjectionFromTo I J Q w)
    (gprod : M.IsCartesianProduct I G T T) (hinj : M.IsSetInjectionFromTo I H G w)
    (ps : M.IsPowerSetOf Pω w) (code : M.Domain) :
    ∃κ B P F D,
      VpPayloadTable (M:=M) A code θ P∧
      M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ∧
      M.IsInfiniteCardinal I w κ∧M.mem κ θ∧
      M.TransitiveSet B∧M.mem B D∧
      M.mem w B∧M.mem R B∧M.mem T B∧M.mem Q B∧M.mem G B∧M.mem J B∧M.mem H B∧M.mem Pω B∧
      M.TransitiveSet D∧Rd_closed_d D∧
      (∀x,M.mem x D↔∃α Y,Rd_entry_d α Y F∧M.mem x Y)∧
      (∀x,M.mem x D→∃U,M.mem U D∧M.TransitiveSet U∧M.mem x U)∧
      (∀a,M.IsOrdinal a→(M.mem a D↔M.mem a θ))∧
      (∀a Y,Rd_entry_d a Y F→M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ)∧
      ∃ne : Nonempty {x // M.mem x D},(rt_model_l D ne).Models KPi∧
      Sep_schema_d (rt_model_l D ne)∧
      (∀{n} (φ : BinarySchema n) (ρ : Env (rt_model_l D ne) n)
        (A : (rt_model_l D ne).Domain),
        (∀x,(rt_model_l D ne).mem x A→∃ y,φ.denote ρ x y)→
        ∃Y : (rt_model_l D ne).Domain,∀x,(rt_model_l D ne).mem x A→
        ∃y,(rt_model_l D ne).mem y Y∧φ.denote ρ x y)∧
      (∃wd : M.mem w D,∃pd : M.mem Pω D,(rt_model_l D ne).IsPowerSetOf ⟨Pω,pd⟩ ⟨w,wd⟩)∧
      (∀L, (∀i,M.mem i w→∃y,M.mem y R∧Rd_entry_d i y L)→
        ∃V,M.mem V D∧M.IsSetFunctionFromTo I V w R∧∀i y,Rd_entry_d i y V→Rd_entry_d i y L) := by
  obtain ⟨κ,inf,κθ,wθ,rc,reg,card,counts,limit⟩ := vp_hartogs_rank_parameters C real th
  obtain ⟨B,bt,bc,wb,rb,tb,qb,gb,jb,hb,pb⟩ := vp_rank_tc_base C real inf rc space prod inj gprod hinj ps
  have base := vp_rank_transitive_base_tc C real.1 inf bt bc
  obtain ⟨U,ut⟩ := ZF.tc_exists_l I Z R
  have rsmall : ∃U,Tc_d (M:=M) R U∧M.CardinalLessOrEqual I U κ :=
    ⟨U,ut,tc_reals_bound_l C real.1 inf (fun r rr=>fn0_of_function_l K ((real.2 r).mp rr)) rc ut⟩
  obtain ⟨P,V,pf,pt,psmall⟩ := vp_payload_table_exists C real.1 inf th.1 counts rsmall af ad (T:=code) rows
  obtain ⟨F,rec⟩ := vp_growing_chart_exists Z B P θ th.1
  have bdY := vp_growing_chart_cardinal C real.1 inf rec counts pf.1 pf.2.1 psmall base
  have stages a Y (aY : Rd_entry_d a Y F) : M.TransitiveSet Y∧M.CardinalLessOrEqual I Y κ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yt,_,_⟩ := vp_grow_chart_stage Z rec aY
    exact ⟨yt,bdY a Y aY⟩
  obtain ⟨D,tr,cl,bd,read,enc,_⟩ := vp_growing_union_exists Z rec ⟨κ,κθ⟩ limit
  have ne : Nonempty {x // M.mem x D} := ⟨⟨B,bd⟩⟩
  have wd := tr B bd w wb
  have pd := tr B bd Pω pb
  have sep : Sep_schema_d (rt_model_l D ne) := vp_rank_full_separation C rec read reg κθ wθ limit real.1 inf bdY tr cl enc ne
  have coll {n} (φ : BinarySchema n) (ρ : Env (rt_model_l D ne) n) (L : (rt_model_l D ne).Domain) :=
    vp_rank_full_collection C rec read reg κθ limit stages tr ne φ ρ L
  have kp := vp_rank_model_kpi Z tr cl enc ne real.1 wd sep coll
  refine ⟨κ,B,P,F,D,pt,rec,inf,κθ,bt,bd,wb,rb,tb,qb,gb,jb,hb,pb,tr,cl,read,enc,
    vp_growing_ord_exact Z rec read card κθ bdY,stages,ne,kp,sep,coll,⟨wd,pd,vp_rank_pomega tr ne wd pd ps⟩,?_⟩
  intro L total
  exact vp_rank_real_choice C real prod inj tr cl bd bt wb rb qb jb L total
#print axioms vp_rank_actual_model
end UltimateL.RouteCol
