import ColumnFactorTraceCertificate
import ColumnZhuFactorOldRealAlign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

include ZE in
theorem zhu_factor_trace_certificate (e : FullMap M E)
    {w R S A c o γ η V F X P L fs fi fγ ft fa fb : M.Domain}
    {H Q h B s r d t a b : E.Domain}
    (real : Baire_d J w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (src : FactorTraceSource Z w R S A c o γ η V F X)
    (read : FactorCollapseRead e X H Q h B)
    (sv : FactorValue e Q h fs s) (sc : FactorConst (M:=M) R S fs)
    (iv : FactorValue e Q h fi r) (ic : ∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (gv : FactorValue e Q h fγ d) (gc : FactorConst (M:=M) R γ fγ)
    (tv : FactorValue e Q h ft t) (av : FactorValue e Q h fa a) (bv : FactorValue e Q h fb b)
    (dat : ∀ x t' a' b',Rd_entry_d x t' ft → Rd_entry_d x a' fa → Rd_entry_d x b' fb →
      FactorFiniteSeed (M:=M) S x γ t' ∧ FactorTraceValue (M:=M) S R A c o x a' ∧ La0_d t' b' a')
    (od : E.IsOrdinal d) :
    ∀ U,Seed (M:=E) s r U → La_d U a := by
  have localval f v (fv : FactorValue e Q h f v) x (xr : M.mem x R) :
      ∃u,Rd_entry_d x u f := ((src.sections f).mp (read.bounds f v fv).1).1.2.1 x xr |>.imp fun _ h=>h.2
  have sub p (pg : E.mem (e.map p) H) := (pc.sub p (gen.proper p pg).1)
  obtain ⟨p,pg⟩ := gen.inhabited
  let φ : Formula 1 4 := factorFiniteSeed_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : φ.FreeClosed := by decide
  have tt := (zhu_factor_los_native4 Z ZE e real ord pc order gen src.sections src.carrier src.trans src.zero read
    sv iv gv tv (φ:=φ) (factorFiniteSeed_delta ..) cl (A:=fun s r d t=>FactorFiniteSeed (M:=M) s r d t)
    (C:=fun s r d t=>FactorFiniteSeed (M:=E) s r d t)
    (fun ρ=>factorFiniteSeed_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (fun ρ=>factorFiniteSeed_sat_l ZE.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3))).mp (by
      refine ⟨p,pg,fun x xp=>?_⟩
      have xr := sub p pg x xp
      obtain ⟨t',xt⟩ := localval ft t tv x xr
      obtain ⟨a',xa⟩ := localval fa a av x xr
      obtain ⟨b',xb⟩ := localval fb b bv x xr
      exact ⟨S,x,γ,t',(factor_const_read Z sc x S).mpr ⟨xr,rfl⟩,(ic x x).mpr ⟨xr,rfl⟩,
        (factor_const_read Z gc x γ).mpr ⟨xr,rfl⟩,xt,(dat x t' a' b' xt xa xb).1⟩)
  let ψ : Formula 1 3 := la0_m (.bound 0) (.bound 1) (.bound 2)
  have pcl : ψ.FreeClosed := la0_m_freeClosed _ _ _ rfl rfl rfl
  have ba := (zhu_factor_los_native3 Z ZE e real ord pc order gen src.sections src.carrier src.trans src.zero read
    tv bv av (φ:=ψ) (la0_delta_l ..) pcl (A:=fun t b a=>La0_d t b a)
    (C:=fun t b a=>La0_d t b a)
    (fun ρ=>la0_sat_l K ρ (.bound 0) (.bound 1) (.bound 2))
    (fun ρ=>la0_sat_l KE ρ (.bound 0) (.bound 1) (.bound 2))).mp (by
      refine ⟨p,pg,fun x xp=>?_⟩
      have xr := sub p pg x xp
      obtain ⟨t',xt⟩ := localval ft t tv x xr
      obtain ⟨a',xa⟩ := localval fa a av x xr
      obtain ⟨b',xb⟩ := localval fb b bv x xr
      exact ⟨t',b',a',xt,xb,xa,(dat x t' a' b' xt xa xb).2.2⟩)
  intro U seed
  exact la_seed_mono_l ZE seed.transitive
    (finite_seed_in_relative ZE seed od tt) ((la_witness_l t ZE.1 a).mpr ⟨b,ba⟩)

#print axioms zhu_factor_trace_certificate
end UltimateL.RouteCol
