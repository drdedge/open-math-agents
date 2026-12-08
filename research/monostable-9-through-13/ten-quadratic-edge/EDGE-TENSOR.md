# Quadratic edge moments and facet integrals

Write Hᵢ=area(Fᵢ)/(3V|aᵢ|), so the Hᵢ sum to one. Let Wᵢⱼ=length(e)/(V|aᵢ×aⱼ|). For any polynomial f of degree at most two, the boundary weights below use its uniform edge average, including the endpoint cross term.

For a differentiable f on facet i, let p=aᵢ/|aᵢ|² and tⱼ be the tangent part of aⱼ. The planar divergence theorem gives

    Σⱼ(Wᵢⱼ/3) Eₑf tⱼ = Hᵢ Eᵢ[∇f−(p·∇f)aᵢ].
    Σⱼ(Wᵢⱼ/3) Eₑf (1−aⱼ·p) = Hᵢ Eᵢ[2f+(x−p)·∇f].

Subtract aᵢ times the second identity from the first. For affine factors A(x)=α+u·x and B(x)=β+v·x, put S_Aᵢ=Hᵢ EᵢA, S_Bᵢ=Hᵢ EᵢB and Tᵢ=Hᵢ Eᵢ(AB). The resulting local equation is

    Σⱼ(Wᵢⱼ/3) Eₑ(AB)(aⱼ−aᵢ)
      = u S_Bᵢ + v S_Aᵢ + (α S_Bᵢ+β S_Aᵢ−4Tᵢ)aᵢ.

Global constant-vector divergence gives Σᵢ S_Aᵢaᵢ=u/3 and Σᵢ S_Bᵢaᵢ=v/3. Multiplying the local identities by the facet normals and summing gives the tensor

    Σₑ(Wₑ/3) Eₑ(AB)(aᵢ−aⱼ)(aᵢ−aⱼ)ᵀ
      = Σᵢ(4Tᵢ−α S_Bᵢ−β S_Aᵢ)aᵢaᵢᵀ − (uvᵀ+vuᵀ)/3.

When AB is nonnegative on the edges, the left side is positive semidefinite. When A=B, the corresponding tensor trace is a positive semidefinite quadratic form over affine functions A. Similarly, if xᵢ=w·aᵢ and every xᵢ inside U is at most every xⱼ outside it, summing the local identity projected on w gives a nonnegative flux for AB≥0. Each surviving cut edge has nonnegative gap xⱼ−xᵢ. For A=B this flux is another positive semidefinite quadratic form in the coefficients of A. For slacks or complements 0≤A,B≤4, the AB flux is at most four times the A flux and four times the B flux.

Run `python -IB edge_controls.py` here to verify the ten basis products independently on nine centered solids.
