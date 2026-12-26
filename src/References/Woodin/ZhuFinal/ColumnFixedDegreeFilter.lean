import ColumnFixedDegreeQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem large_filter_and {D U : M.Domain} {A B : M.Domain→Prop}
    (ultra : Maximal_d (ℳ:=M) D U) :
    GroundLarge (fun p=>M.mem p U) (fun x=>A x∧B x) ↔
      GroundLarge (fun p=>M.mem p U) A ∧ GroundLarge (fun p=>M.mem p U) B := by
  constructor
  · rintro ⟨p,pu,h⟩; exact ⟨⟨p,pu,fun x xp=>(h x xp).1⟩,⟨p,pu,fun x xp=>(h x xp).2⟩⟩
  · rintro ⟨⟨p,pu,pa⟩,⟨q,qu,qb⟩⟩
    obtain ⟨r,ru,rp,rq⟩ := ultra.1.2.2.2 p q pu qu
    exact ⟨r,ru,fun x xr=>⟨pa x (rp x xr),qb x (rq x xr)⟩⟩

include Z in
theorem large_filter_not {D U : M.Domain} {A : M.Domain→Prop}
    (ultra : Maximal_d (ℳ:=M) D U)
    (code : ∃ P,∀ x,M.mem x P↔M.mem x D ∧ A x) :
    GroundLarge (fun p=>M.mem p U) (fun x=>¬ A x) ↔ ¬ GroundLarge (fun p=>M.mem p U) A := by
  constructor
  · rintro ⟨p,pu,pa⟩ ⟨q,qu,qa⟩
    obtain ⟨r,ru,rp,rq⟩ := ultra.1.2.2.2 p q pu qu
    obtain ⟨x,xr⟩ := ultra.2.1 r ru
    exact pa x (rp x xr) (qa x (rq x xr))
  · intro no
    obtain ⟨P,pr⟩ := code
    obtainₛ C,cr := ⟪x∈D | x∉P⟫
    obtainₛ W,pw := ⟪𝒫(D)⟫
    rcases maximal_decides_d K pw ultra (fun x xp=>((pr x).mp xp).1) cr with pu|cu
    · exact (no ⟨P,pu,fun x xp=>((pr x).mp xp).2⟩).elim
    · exact ⟨C,cu,fun x xc ax=>((cr x).mp xc).2 ((pr x).mpr ⟨((cr x).mp xc).1,ax⟩)⟩

theorem fixed_discord_section {D V X f g p o : M.Domain}
    (space : M.IsFunctionSpace J X D V) (tr : M.TransitiveSet V) (ov : M.mem o V)
    (od : ∀ y,M.mem y V→Ob_d p y)
    (fx : M.mem f X) (gx : M.mem g X) :
    ∃h,M.mem h X ∧ ∀ x a b y,Rd_entry_d x a f → Rd_entry_d x b g → Rd_entry_d x y h →
      a≠b → (M.mem y a∧¬M.mem y b)∨(M.mem y b∧¬M.mem y a) := by
  have ff := (space f).mp fx
  have gf := (space g).mp gx
  obtainₛ C,cr := ⟪D ∪ V⟫
  obtainₛ P,_pr,rd := ⟪x,y ∈ C | FactorDiscord(f,g,x,y) ∨
    (y=o ∧ ∃a,rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,a,g))⟫ using J
  obtain ⟨h,hf,hr⟩ := fixed_od_uniformize Z (p:=p) (P:=P) (D:=D) (Y:=V) (by
    intro x xd
    obtain ⟨a,aV,xa⟩ := ff.2.2 x xd
    obtain ⟨b,bV,xb⟩ := gf.2.2 x xd
    by_cases eq : a=b
    · exact ⟨o,ov,(rd x o).mpr ⟨(cr x).mpr (.inl xd),(cr o).mpr (.inr ov),.inr ⟨rfl,a,xa,eq.symm ▸ xb⟩⟩,od o ov⟩
    · have dis : ∃y,(M.mem y a∧¬M.mem y b)∨(M.mem y b∧¬M.mem y a) := by
        apply Classical.byContradiction
        intro no
        exact eq (Z.1.eq_of_same_members a b (fun y=>⟨fun ya=>Classical.byContradiction (fun nb=>no ⟨y,.inl ⟨ya,nb⟩⟩),
          fun yb=>Classical.byContradiction (fun na=>no ⟨y,.inr ⟨yb,na⟩⟩)⟩))
      obtain ⟨y,dy⟩ := dis
      have yV := dy.elim (fun h=>tr a aV y h.1) (fun h=>tr b bV y h.1)
      exact ⟨y,yV,(rd x y).mpr ⟨(cr x).mpr (.inl xd),(cr y).mpr (.inr yV),.inl ⟨a,b,xa,xb,dy⟩⟩,od y yV⟩)
  refine ⟨h,(space h).mpr hf,?_⟩
  intro x a b y xa xb xy ne
  rcases ((rd x y).mp (hr x y xy)).2.2 with ⟨a',b',xa',xb',dy⟩|⟨_,u,xu,xu'⟩
  · exact ff.1.2 x a' a xa' xa ▸ gf.1.2 x b' b xb' xb ▸ dy
  · exact (ne ((ff.1.2 x a u xa xu).trans (gf.1.2 x u b xu' xb))).elim

#print axioms large_filter_and
#print axioms large_filter_not
#print axioms fixed_discord_section
end UltimateL.RouteCol
