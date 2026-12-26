import RouteAAuthenticSupport
import RouteAAuthenticRoot
import RouteAFixedWitness
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.RouteAOriginal.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

inductive TapeKind where | pair | seq | syn
noncomputable def tapeFormula : TapeKind → Formula 1 3
 | .pair => oc_pair_m (𝒞:=kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
 | .seq => oc_seq_m (𝒞:=kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
 | .syn => sc_num_m (𝒞:=kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
theorem tapeCl (k) : (tapeFormula k).FreeClosed := by
  cases k
  · apply oc_pair_m_freeClosed <;> rfl
  · apply oc_seq_m_freeClosed <;> rfl
  · apply sc_num_m_freeClosed <;> rfl

def Tape (C : M.Domain) : TapeKind → (Fin 3 → M.Domain) → Prop
 | .pair,v => GhPairCert J C (v 0) (v 1) (v 2)
 | .seq,v => GhSeqTape Z C (v 0) (v 1) (v 2)
 | .syn,v => GhSyntaxTape Z C (v 0) (v 1) (v 2)

theorem tape_read {C : M.Domain} (tc : M.TransitiveSet C) (nc : Nonempty {x // M.mem x C}) (rc : Rd_closed_d C)
    (k : TapeKind) (e : Env (rt_model_l C nc) 3) :
    Formula.satisfies e (tapeFormula k) ↔ Tape Z C k (fun j=>(e.bound j).val) := by
  let I := rt_pair_l tc nc Z.1 (gh_rud_pair Z rc)
  have ex := rt_model_ext_l Z.1 tc nc
  cases k
  · exact (oc_pair_sat_l I ex e _ _ _).trans (gh_pair_cert_read Z tc nc rc ..)
  · exact (oc_seq_sat_l I ex e _ _ _).trans (gh_seq_tape_read Z tc nc rc ..)
  · exact (sc_num_sat_l I ex e _ _ _).trans (gh_syntax_tape_read Z tc nc rc ..)

theorem tape_up {C D : M.Domain} (inc : M.MemberSubset C D) (k : TapeKind) (p : Fin 3 → M.Domain) :
    Tape Z C k p → Tape Z D k p := by
  cases k
  · exact gh_pair_cert_up Z inc
  · exact routeA_seq_up Z inc
  · exact routeA_syntax_up Z inc

def TapeMenu (Cs w Ops R : M.Domain) : Prop := ∀k,Served Cs w Ops R (tapeFormula k) (tapeCl k)

/-- Input support is original GhCarries (hence all nonstandard rows
are included). The output uses the same three transported parameters.
Direct transfer is licensed only for the three monotone tape pieces. -/
theorem tape_transfer {U H T P Cs w Ops R h0 S β : M.Domain} (sys : System Z U H T P Cs w Ops R h0)
    (lev : Ja_d S β U) (rud : RudMenu Cs w Ops R) (stock : TapeMenu Cs w Ops R)
    (k : TapeKind) (a b : Fin 3 → M.Domain) (map : ∀j,Rd_entry_d (a j) (b j) P)
    (carry : GhCarries (M:=M) S β (fun C=>Tape Z C k a)) : Tape Z T k b := by
  obtain ⟨u,ub,L,jl,keep⟩ := carry
  have lu := ja_mem_l S (ZF.models_kpi_l Z) ub jl.2 lev.2
  obtain ⟨i,C,D,ic,cd,hc,ins,_⟩ := twin_cover Z sys (L :: List.ofFn a) [] (fun x hx=>by
    rcases List.mem_cons.mp hx with h|h
    · exact h ▸ lu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact sys.sub _ (sys.iso.function.bound_l (map j)).1) (by simp)
  have tc := (sys.cells i C ic).1
  have rc := (sys.cells i C ic).2
  obtain ⟨nc,nd,e,f,params,cmp⟩ := paired_cell_formula Z sys.tt sys.iso tc rc cd sys.pairH sys.apps h0 hc sys.ht
    (tapeFormula k) (tapeCl k) (stock k i C ic) a b (fun j=>ins _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩))) map
  have old := keep C (tc L (ins _ (.head _)))
  have ep : (fun j=>(e.bound j).val)=a := funext (fun j=>(params j).1)
  have fp : (fun j=>(f.bound j).val)=b := funext (fun j=>(params j).2)
  have yes := (tape_read Z tc nc rc k e).mpr (ep.symm ▸ old)
  have td := (restrict_collapse_cell Z sys.tt sys.iso tc cd).1
  have new' := (tape_read Z td nd (image_rud Z sys rud ic cd) k f).mp (cmp.mp yes)
  exact tape_up Z (sys.tt D (sys.iso.function.bound_l cd).2) k b (fp ▸ new')

#print axioms tape_read
#print axioms tape_transfer
end UltimateL.RouteA
