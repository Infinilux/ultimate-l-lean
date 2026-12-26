import UBDerivedFiniteFubiniReach
import YesMetaZFC.Model.Forcing.Reflection.Criterion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_checked_value {P L b x a:M.Domain}(O:Cond_order_d M P L P)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀c,Gval_d M P L P G c (e.map c))
    (ck:Check_d M b x a):Qval_d M P L P G a (e.map x):=by
  obtain ⟨y,ty⟩:=name_value_l (R:=L) (z:=P) (U:=G)
    (check_name_l M (check_range_l M Z) (gen.proper b bg).1 ck)
  exact ((ground x).unique_l O Z gen ⟨b,a,bg,ck,ty⟩).symm ▸ ty

include Z in
theorem vp_checked_mem_truth {P L b x a τ p:M.Domain}(O:Cond_order_d M P L P)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(pg:G p)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀c,Gval_d M P L P G c (e.map c))
    (ck:Check_d M b x a)
    {T:(extension_l M Z P L P G).Domain}(tv:Qval_d M P L P G τ T)
    (h:Mem_force_d M P L P p a τ):(extension_l M Z P L P G).mem (e.map x) T:=by
  let φ:Formula 1 2:=.mem (.bound 0) (.bound 1)
  let ρ:Env M 2:=⟨fun i=>[a,τ].get i,fun _=>b⟩
  let η:Env (extension_l M Z P L P G) 2:=⟨fun i=>[e.map x,T].get i,fun _=>T⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=Fin.cases (vp_checked_value Z O gen bg e ground ck)
    (Fin.cases tv (fun i=>i.elim0)) i
  exact (forcing_closed_truth_l Z O gen φ ⟨rfl,rfl⟩ ρ η vals).mp
    ⟨p,pg,(forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p).mpr h⟩

include Z in
theorem vp_checked_mem_force {P L b x a τ p:M.Domain}(count:∃d:Nat→M.Domain,Function.Surjective d)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (pp:M.mem p P)(ck:Check_d M b x a)(nt:Name_d M P τ)
    (valid:∀ G,(gen:Generic_d M P L P G)→G p→
      ∀ (e:FullMap M (extension_l M Z P L P G)), (∀c,Gval_d M P L P G c (e.map c))→
      ∀ T,Qval_d M P L P G τ T→(extension_l M Z P L P G).mem (e.map x) T):
    Mem_force_d M P L P p a τ:=by
  obtain ⟨d,onto⟩:=count
  let φ:Formula 1 2:=.mem (.bound 0) (.bound 1)
  let ρ:Env M 2:=⟨fun i=>[a,τ].get i,fun _=>b⟩
  have names i:Name_d M P (ρ.bound i):=Fin.cases (check_name_l M (check_range_l M Z) bp ck)
    (Fin.cases nt (fun i=>i.elim0)) i
  apply (forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p).mp
  refine forces_countable_l O Z d onto φ ⟨rfl,rfl⟩ ρ names pp (fun eq=>KP.mem_irrefl_d K P (eq ▸ pp)) ?_
  intro G gen pg η vals
  have bg:=gen.upward p b pg bp (top p pp)
  obtain ⟨em,c,full,inj⟩:=check_map_l O Z gen bg
  let e:FullMap M (extension_l M Z P L P G):=⟨em,inj,full⟩
  have ground x:Gval_d M P L P G x (e.map x):=(gval_check_map_l O Z gen bg em c x (em x)).mpr rfl
  have ae:η.bound 0=e.map x:=(qval_unique_l (vals 0) (vp_checked_value Z O gen bg e ground ck))
  have mem:=valid G gen pg e ground (η.bound 1) (vals 1)
  change (extension_l M Z P L P G).mem (η.bound 0) (η.bound 1)
  rw [ae]
  exact mem

#print axioms vp_checked_value
#print axioms vp_checked_mem_truth
#print axioms vp_checked_mem_force
end UltimateL.HODSeat.RelativeDegree.Vopenka
